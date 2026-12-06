module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, Joseph M. Shunia, "On
   modular representations of C-recursive integer sequences", arXiv:2502.16928 (v1),
   https://arxiv.org/abs/2502.16928. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Algebra.Polynomial.Reverse
public import Papers.arxiv_2502_16928.Prerequisites

/-!
# Mod-Mod Representations of C-Recursive Sequences

This module formalizes Section 1 (`main.tex:80–126`, rational generating function to
div-mod bridge) and Section 3 (`main.tex:197–258`) of Mihai Prunescu and
Joseph M. Shunia, *On modular representations of C-recursive integer sequences*
(`arXiv:2502.16928v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_16928.isCFinite_rat_of_genFun`,
  `Papers.arxiv_2502_16928.isCFinite_complex_of_genFun`,
  `Papers.arxiv_2502_16928.genFunRadius_pos_of_genFun`,
  `Papers.arxiv_2502_16928.eval_mul_genFunEval_eq_of_lt_genFunRadius`: rational generating
  function bridge to C-finiteness over `ℚ` and `ℂ`, positive convergence radius, and real series
  evaluation.
* `Papers.arxiv_2502_16928.leadingCoeff_reflect_pos_of_genFun`,
  `Papers.arxiv_2502_16928.leadingCoeff_reflect_denom_pos`,
  `Papers.arxiv_2502_16928.exists_divMod_of_rational_genFun`: positivity of reflected leading
  coefficients and eventual div-mod representation for all `c ≥ c₀` (`c₀ ≥ 8`) and `n ≥ 1`.
* `Papers.arxiv_2502_16928.exists_ge_modMod_of_eventually_divMod`: general modular-arithmetic
  shortcut converting an eventual div-mod representation into a single unified mod-mod formula for
  all `n ≥ 1`.
* `Papers.arxiv_2502_16928.exists_modMod_of_coeff_zero_neg`,
  `Papers.arxiv_2502_16928.exists_modMod_of_coeff_zero_pos`: double-remainder (`mod-mod`)
  representations for negative and positive reflected constant terms.
* `Papers.arxiv_2502_16928.exists_ge_modMod_one_formula`: unified sign-parameterized mod-mod
  formula at an arbitrarily large base `e ≥ c`.
* `Papers.arxiv_2502_16928.exists_shift_pow_succ_modMod_of_int_genFun`: extension to arbitrary
  integer C-recursive sequences `t : ℕ → ℤ` via geometric shift `s n = t n + h ^ (n + 1)`.
* `Papers.arxiv_2502_16928.exists_modMod_fib`,
  `Papers.arxiv_2502_16928.exists_modMod_mersenne`,
  `Papers.arxiv_2502_16928.exists_shift_pow_succ_modMod_lucasU_oscillating`,
  `Papers.arxiv_2502_16928.theoApplication_zero_counterexample`: non-degenerate witnesses and
  necessity counterexample for Theorem 3.1 / Corollary 3.1.

## Source correspondence

* Section 1 (`main.tex:91–105`): `isCFinite_rat_of_genFun`,
  `isCFinite_complex_of_genFun`, `genFunRadius_pos_of_genFun`,
  `eval_mul_genFunEval_eq_of_lt_genFunRadius`, `leadingCoeff_reflect_pos_of_genFun`,
  `leadingCoeff_reflect_denom_pos`, `exists_divMod_of_rational_genFun`.
* Theorem 3.1 (Section 3, `main.tex:199–213`): `exists_ge_modMod_of_eventually_divMod`,
  `exists_modMod_of_coeff_zero_neg`, `exists_modMod_of_coeff_zero_pos`,
  `theoApplication_zero_counterexample`.
* Corollary 3.1 (Section 3, `main.tex:238–247`): `exists_ge_modMod_one_formula`.
* Remark 3.1 (Section 3, `main.tex:249–252`): `exists_shift_pow_succ_modMod_of_int_genFun`.
-/

public section

namespace Papers.arxiv_2502_16928

open Polynomial
open scoped PowerSeries

/-! ### 1. Rational generating function bridge and div-mod representation -/

private theorem powerSeries_map_coe_poly {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : R[X]) :
    PowerSeries.map f (P : R⟦X⟧) = ((P.map f : S[X]) : S⟦X⟧) := by
  ext n
  simp

private theorem isCFinite_rat_of_int_genFun {t : ℕ → ℤ} {A B : ℤ[X]} (hB0 : B.coeff 0 ≠ 0)
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk t = (A : ℤ⟦X⟧)) :
    LinearRecurrence.IsCFinite (fun n ↦ (t n : ℚ)) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hgen
  rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_coe_poly] at hmap
  have hmk : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk t) =
      PowerSeries.mk (fun n ↦ (t n : ℚ)) := by
    ext n
    simp
  rw [hmk] at hmap
  have hunit : IsUnit ((B.map (Int.castRingHom ℚ)).coeff 0) := by
    rw [Polynomial.coeff_map, eq_intCast]
    exact IsUnit.mk0 (B.coeff 0 : ℚ) (Int.cast_ne_zero.mpr hB0)
  rw [LinearRecurrence.isCFinite_iff]
  exact LinearRecurrence.exists_isSolution_of_coe_mul_mk_eq_coe hunit hmap

private theorem isCFinite_complex_of_int_genFun {t : ℕ → ℤ} {A B : ℤ[X]} (hB0 : B.coeff 0 ≠ 0)
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk t = (A : ℤ⟦X⟧)) :
    LinearRecurrence.IsCFinite (fun n ↦ (t n : ℂ)) := by
  have hrat := isCFinite_rat_of_int_genFun hB0 hgen
  have hmap := hrat.map (Rat.castHom ℂ)
  have hcomp : ((Rat.castHom ℂ) ∘ fun n ↦ (t n : ℚ)) = fun n ↦ (t n : ℂ) := by
    ext n
    simp
  rwa [hcomp] at hmap

/-- If `t : ℕ → ℕ` has rational generating function `A / B` over `ℤ` with `0 < B.coeff 0`, then
`n ↦ (t n : ℚ)` is C-finite over `ℚ`. -/
theorem isCFinite_rat_of_genFun {t : ℕ → ℕ} {A B : ℤ[X]} (hB0 : 0 < B.coeff 0)
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧)) :
    LinearRecurrence.IsCFinite (fun n ↦ (t n : ℚ)) := by
  have h := isCFinite_rat_of_int_genFun hB0.ne' hgen
  simpa using h

/-- If `t : ℕ → ℕ` has rational generating function `A / B` over `ℤ` with `0 < B.coeff 0`, then
`n ↦ (t n : ℂ)` is C-finite over `ℂ`. -/
theorem isCFinite_complex_of_genFun {t : ℕ → ℕ} {A B : ℤ[X]} (hB0 : 0 < B.coeff 0)
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧)) :
    LinearRecurrence.IsCFinite (fun n ↦ (t n : ℂ)) := by
  have h := isCFinite_complex_of_int_genFun hB0.ne' hgen
  simpa using h

/-- Every natural-number sequence with a rational generating function `A / B` (`0 < B.coeff 0`) has
strictly positive radius of convergence at `0`. -/
theorem genFunRadius_pos_of_genFun {t : ℕ → ℕ} {A B : ℤ[X]} (hB0 : 0 < B.coeff 0)
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧)) :
    0 < genFunRadius t := by
  obtain ⟨g, hg1, hbound⟩ :=
    exists_norm_lt_pow_succ_of_isCFinite (isCFinite_complex_of_genFun hB0 hgen)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hle : ENNReal.ofReal (g : ℝ)⁻¹ ≤ genFunRadius t := by
    refine le_genFunRadius_of_bound (C := (g : ℝ)) (B := (g : ℝ)) hg_pos fun k ↦ ?_
    have hk := hbound k
    rw [Complex.norm_natCast, pow_succ'] at hk
    exact hk.le
  have hpos : (0 : ENNReal) < ENNReal.ofReal (g : ℝ)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr hg_pos)
  exact hpos.trans_le hle

private theorem partialSumPoly_coeff (t : ℕ → ℕ) (N k : ℕ) :
    (∑ m ∈ Finset.range (N + 1), Polynomial.C (t m : ℤ) * Polynomial.X ^ m).coeff k =
      if k ≤ N then (t k : ℤ) else 0 := by
  rw [finsetSum_coeff]
  by_cases hk : k ≤ N
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      simp [hmk.symm]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hkm : k ≠ m := fun h ↦ hk (h ▸ hmN)
    simp [hkm]

private theorem eval_real_eq_sum_range (P : ℤ[X]) {M : ℕ} (hM : P.natDegree ≤ M) (x : ℝ) :
    Polynomial.eval x (P.map (Int.castRingHom ℝ)) =
      ∑ k ∈ Finset.range (M + 1), (P.coeff k : ℝ) * x ^ k := by
  have hP : P = ∑ k ∈ Finset.range (M + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    ext k
    rw [finsetSum_coeff]
    by_cases hk : k ≤ M
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        simp [hmk.symm]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
    · rw [coeff_eq_zero_of_natDegree_lt (hM.trans_lt (not_le.mp hk)), Finset.sum_eq_zero]
      intro m hm
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hkm : k ≠ m := fun h ↦ hk (h ▸ hmM)
      simp [hkm]
  conv_lhs => rw [hP]
  rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    eq_intCast]

/-- Inside the convergence disk `ENNReal.ofReal |x| < genFunRadius t`, a rational formal power
series identity `(B : ℤ⟦X⟧) * PowerSeries.mk (t ·) = (A : ℤ⟦X⟧)` evaluates to the real identity
`Polynomial.eval x (B.map (Int.castRingHom ℝ)) * genFunEval t x =
Polynomial.eval x (A.map (Int.castRingHom ℝ))`. -/
theorem eval_mul_genFunEval_eq_of_lt_genFunRadius {t : ℕ → ℕ} {A B : ℤ[X]}
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧))
    {x : ℝ} (hx : ENNReal.ofReal |x| < genFunRadius t) :
    Polynomial.eval x (B.map (Int.castRingHom ℝ)) * genFunEval t x =
      Polynomial.eval x (A.map (Int.castRingHom ℝ)) := by
  have hs := summable_genFun_of_lt_genFunRadius hx
  have htend_zero := hs.tendsto_atTop_zero
  set S : ℕ → ℤ[X] := fun N ↦
    ∑ m ∈ Finset.range (N + 1), Polynomial.C (t m : ℤ) * Polynomial.X ^ m
  set M : ℕ := max A.natDegree B.natDegree
  have hBM : B.natDegree ≤ M := le_max_right _ _
  have hAM : A.natDegree ≤ M := le_max_left _ _
  have hS_eval (N : ℕ) :
      Polynomial.eval x ((S N).map (Int.castRingHom ℝ)) =
        ∑ m ∈ Finset.range (N + 1), (t m : ℝ) * x ^ m := by
    simp [S, Polynomial.eval_map, Polynomial.eval₂_finsetSum]
  have hS_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ Polynomial.eval x ((S N).map (Int.castRingHom ℝ)))
        Filter.atTop (nhds (genFunEval t x)) := by
    simp_rw [hS_eval, genFunEval_def]
    exact hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hlhs_tendsto :
      Filter.Tendsto
        (fun N : ℕ ↦
          Polynomial.eval x (B.map (Int.castRingHom ℝ)) *
            Polynomial.eval x ((S N).map (Int.castRingHom ℝ)) -
            Polynomial.eval x (A.map (Int.castRingHom ℝ)))
        Filter.atTop
        (nhds (Polynomial.eval x (B.map (Int.castRingHom ℝ)) * genFunEval t x -
          Polynomial.eval x (A.map (Int.castRingHom ℝ)))) :=
    (hS_tendsto.const_mul _).sub_const _
  have herr_eq : ∀ N : ℕ, M ≤ N →
      Polynomial.eval x (B.map (Int.castRingHom ℝ)) *
          Polynomial.eval x ((S N).map (Int.castRingHom ℝ)) -
          Polynomial.eval x (A.map (Int.castRingHom ℝ)) =
        ∑ j ∈ Finset.Icc 1 M,
          ∑ i ∈ Finset.Icc j M,
            (B.coeff i : ℝ) * x ^ i * ((t (N + j - i) : ℝ) * x ^ (N + j - i)) := by
    intro N hMN
    set E : ℤ[X] := B * S N - A
    have hE_deg : E.natDegree ≤ N + M := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_sub]
      have hA0 : A.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hBS0 : (B * S N).coeff k = 0 := by
        refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
        have hSN_deg : (S N).natDegree ≤ N := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro m hm
          rw [partialSumPoly_coeff, ite_eq_right (not_le.mpr hm)]
        omega
      rw [hBS0, hA0, sub_zero]
    have hE_low {k : ℕ} (hk : k ≤ N) : E.coeff k = 0 := by
      have hgen_k := congrArg (PowerSeries.coeff k) hgen
      rw [Polynomial.coeff_coe, PowerSeries.coeff_mul] at hgen_k
      have hBS_k : (B * S N).coeff k =
          ∑ p ∈ Finset.antidiagonal k, B.coeff p.1 * (t p.2 : ℤ) := by
        rw [coeff_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_eq := Finset.mem_antidiagonal.mp hp
        have hp2 : p.2 ≤ N := by omega
        rw [partialSumPoly_coeff, ite_eq_left hp2]
      have hps_k : (∑ p ∈ Finset.antidiagonal k,
          PowerSeries.coeff p.1 (B : ℤ⟦X⟧) *
            PowerSeries.coeff p.2 (PowerSeries.mk (fun n ↦ (t n : ℤ)))) =
          ∑ p ∈ Finset.antidiagonal k, B.coeff p.1 * (t p.2 : ℤ) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp
      rw [hps_k] at hgen_k
      rw [coeff_sub, hBS_k, hgen_k, sub_self]
    have hE_high {j : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M) :
        E.coeff (N + j) = ∑ i ∈ Finset.Icc j M, B.coeff i * (t (N + j - i) : ℤ) := by
      have hA_zero : A.coeff (N + j) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_sub, hA_zero, sub_zero, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsplit : ∑ i ∈ Finset.range (N + j + 1),
          B.coeff i * (S N).coeff (N + j - i) =
          ∑ i ∈ Finset.Icc j M, B.coeff i * (S N).coeff (N + j - i) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro i hi
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
        · intro i hi hnot
          rw [Finset.mem_range] at hi
          rw [Finset.mem_Icc, not_and_or] at hnot
          rcases hnot with hij | hiM
          · have hgt : N < N + j - i := by omega
            rw [partialSumPoly_coeff, ite_eq_right (not_le.mpr hgt), mul_zero]
          · have hB_zero : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hB_zero, zero_mul]
      rw [hsplit]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hle : N + j - i ≤ N := by omega
      rw [partialSumPoly_coeff, ite_eq_left hle]
    have heval_E :
        Polynomial.eval x (E.map (Int.castRingHom ℝ)) =
          Polynomial.eval x (B.map (Int.castRingHom ℝ)) *
            Polynomial.eval x ((S N).map (Int.castRingHom ℝ)) -
            Polynomial.eval x (A.map (Int.castRingHom ℝ)) := by
      simp [E, Polynomial.map_sub, Polynomial.map_mul]
    rw [← heval_E, eval_real_eq_sum_range E hE_deg x]
    have hrange_split : N + M + 1 = (N + 1) + M := by omega
    rw [hrange_split, Finset.sum_range_add]
    have hlow_sum : ∑ k ∈ Finset.range (N + 1), (E.coeff k : ℝ) * x ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hE_low (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Int.cast_zero, zero_mul]
    rw [hlow_sum, zero_add]
    have hbij : ∑ j' ∈ Finset.range M, (E.coeff (N + 1 + j') : ℝ) * x ^ (N + 1 + j') =
        ∑ j ∈ Finset.Icc 1 M, (E.coeff (N + j) : ℝ) * x ^ (N + j) := by
      refine Finset.sum_bij (fun j' _ ↦ j' + 1) ?_ ?_ ?_ ?_
      · intro j' hj'
        rw [Finset.mem_range] at hj'
        rw [Finset.mem_Icc]
        omega
      · intro j₁ _ j₂ _ h
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j' _
        have hidx : N + 1 + j' = N + (j' + 1) := by omega
        rw [hidx]
    rw [hbij]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [hE_high hj.1 hj.2, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hpow_split : x ^ (N + j) = x ^ i * x ^ (N + j - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [Int.cast_mul, Int.cast_natCast, hpow_split]
    ring
  have herr_tendsto :
      Filter.Tendsto
        (fun N : ℕ ↦
          ∑ j ∈ Finset.Icc 1 M,
            ∑ i ∈ Finset.Icc j M,
              (B.coeff i : ℝ) * x ^ i * ((t (N + j - i) : ℝ) * x ^ (N + j - i)))
        Filter.atTop (nhds 0) := by
    suffices h1 : ∀ j ∈ Finset.Icc 1 M,
        Filter.Tendsto
          (fun N : ℕ ↦
            ∑ i ∈ Finset.Icc j M,
              (B.coeff i : ℝ) * x ^ i * ((t (N + j - i) : ℝ) * x ^ (N + j - i)))
          Filter.atTop (nhds 0) by
      simpa using tendsto_finsetSum _ h1
    intro j _
    suffices h2 : ∀ i ∈ Finset.Icc j M,
        Filter.Tendsto
          (fun N : ℕ ↦ (B.coeff i : ℝ) * x ^ i * ((t (N + j - i) : ℝ) * x ^ (N + j - i)))
          Filter.atTop (nhds 0) by
      simpa using tendsto_finsetSum _ h2
    intro i _
    have hidx : Filter.Tendsto (fun N : ℕ ↦ N + j - i) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b + i, fun N hN ↦ by omega⟩
    simpa using (htend_zero.comp hidx).const_mul ((B.coeff i : ℝ) * x ^ i)
  have hzero_tendsto :
      Filter.Tendsto
        (fun N : ℕ ↦
          Polynomial.eval x (B.map (Int.castRingHom ℝ)) *
            Polynomial.eval x ((S N).map (Int.castRingHom ℝ)) -
            Polynomial.eval x (A.map (Int.castRingHom ℝ)))
        Filter.atTop (nhds 0) := by
    refine herr_tendsto.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    exact (herr_eq N hMN).symm
  have hsub_zero := tendsto_nhds_unique hlhs_tendsto hzero_tendsto
  exact sub_eq_zero.mp hsub_zero

/-! ### 2. Reflected polynomials and the Section 1 div-mod representation -/

/-- If `t : ℕ → ℕ` is nonzero and `(B : ℤ⟦X⟧) * PowerSeries.mk (t ·) = (A : ℤ⟦X⟧)` with
`0 < B.coeff 0` and `A.degree < d`, then the reflected numerator `Polynomial.reflect d A` has
strictly positive leading coefficient. -/
theorem leadingCoeff_reflect_pos_of_genFun {t : ℕ → ℕ} {A B : ℤ[X]} {d : ℕ} (ht : t ≠ 0)
    (hB0 : 0 < B.coeff 0) (hAdeg : A.degree < (d : WithBot ℕ))
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧)) :
    0 < (Polynomial.reflect d A).leadingCoeff := by
  classical
  have hex : ∃ n : ℕ, t n ≠ 0 := by
    by_contra! hzero
    exact ht (funext hzero)
  let k₀ : ℕ := Nat.find hex
  have hk₀_ne : t k₀ ≠ 0 := Nat.find_spec hex
  have hk₀_pos : 0 < (t k₀ : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk₀_ne
  have hk₀_min : ∀ m < k₀, t m = 0 := fun m hm ↦ not_ne_iff.mp (Nat.find_min hex hm)
  have hAk₀ : A.coeff k₀ = B.coeff 0 * (t k₀ : ℤ) := by
    have hcoeff := congrArg (PowerSeries.coeff k₀) hgen
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul] at hcoeff
    rw [← hcoeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      rw [Finset.mem_range] at hi
      have hsub_lt : k₀ - i < k₀ := by omega
      simp [hk₀_min (k₀ - i) hsub_lt]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ k₀))).elim
  have hAk₀_pos : 0 < A.coeff k₀ := by
    rw [hAk₀]
    exact mul_pos hB0 hk₀_pos
  have hk₀_lt_d : k₀ < d := by
    have hle_deg : (k₀ : WithBot ℕ) ≤ A.degree := le_degree_of_ne_zero hAk₀_pos.ne'
    exact WithBot.coe_lt_coe.mp (hle_deg.trans_lt hAdeg)
  have hA_low : ∀ m < k₀, A.coeff m = 0 := by
    intro m hm
    have hcoeff := congrArg (PowerSeries.coeff m) hgen
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_eq := Finset.mem_antidiagonal.mp hp
    have hp2_lt : p.2 < k₀ := by omega
    simp [hk₀_min p.2 hp2_lt]
  have hrefl_deg : (Polynomial.reflect d A).natDegree = d - k₀ := by
    refine le_antisymm ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [coeff_reflect]
      by_cases hjd : j ≤ d
      · rw [revAt_le hjd]
        exact hA_low (d - j) (by omega)
      · rw [revAt_eq_self_of_lt (not_le.mp hjd)]
        refine coeff_eq_zero_of_degree_lt (hAdeg.trans ?_)
        exact WithBot.coe_lt_coe.mpr (not_le.mp hjd)
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_reflect, revAt_le (Nat.sub_le d k₀), Nat.sub_sub_self hk₀_lt_d.le]
      exact hAk₀_pos.ne'
  rw [leadingCoeff, hrefl_deg, coeff_reflect, revAt_le (Nat.sub_le d k₀),
    Nat.sub_sub_self hk₀_lt_d.le]
  exact hAk₀_pos

/-- If `B : ℤ[X]` satisfies `0 < B.coeff 0` and `B.degree = (d : WithBot ℕ)`, then the reflected
denominator `Polynomial.reflect d B` has natural degree `d` and strictly positive leading
coefficient `B.coeff 0`. -/
theorem leadingCoeff_reflect_denom_pos {B : ℤ[X]} {d : ℕ} (hB0 : 0 < B.coeff 0)
    (hBdeg : B.degree = (d : WithBot ℕ)) :
    0 < (Polynomial.reflect d B).leadingCoeff := by
  have hB_natDeg : B.natDegree = d := natDegree_eq_of_degree_eq_some hBdeg
  have hrefl_deg : (Polynomial.reflect d B).natDegree = d := by
    refine le_antisymm ?_ ?_
    · exact natDegree_reflect_le.trans (max_le le_rfl hB_natDeg.le)
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
      exact hB0.ne'
  rw [leadingCoeff, hrefl_deg, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
  exact hB0

private theorem exists_eval_pow_pos_of_leadingCoeff_pos {P : ℤ[X]} (hP : 0 < P.leadingCoeff) :
    ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ c : ℕ, x₀ ≤ c → ∀ n : ℕ, 1 ≤ n → 0 < P.eval ((c : ℤ) ^ n) := by
  let m := P.natDegree
  let S : ℕ := ∑ i ∈ Finset.range m, (P.coeff i).natAbs
  let x₀ : ℕ := max 2 (S + 1)
  refine ⟨x₀, le_max_left _ _, fun c hc n hn ↦ ?_⟩
  have hx_ge_two : (2 : ℤ) ≤ (c : ℤ) ^ n := by
    have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast (le_max_left 2 (S + 1)).trans hc
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
      _ ≤ (c : ℤ) ^ 1 := pow_le_pow_left₀ (by decide) hc2 1
      _ ≤ (c : ℤ) ^ n := pow_le_pow_right₀ (by linarith) hn
  have hx_gt_S : (S : ℤ) < (c : ℤ) ^ n := by
    have hcS : (S + 1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast (le_max_right 2 (S + 1)).trans hc
    have hpow : (c : ℤ) ^ 1 ≤ (c : ℤ) ^ n := pow_le_pow_right₀ (by linarith) hn
    rw [pow_one] at hpow
    linarith
  set x : ℤ := (c : ℤ) ^ n
  have hx_pos : 0 < x := by linarith
  have hx_nonneg : 0 ≤ x := hx_pos.le
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  change 0 < ∑ i ∈ Finset.range m, P.coeff i * x ^ i + P.coeff m * x ^ m
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hlead : 0 < P.coeff m := hP
    rw [hm0] at hlead ⊢
    simpa using hlead
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hlow_abs : |∑ i ∈ Finset.range m, P.coeff i * x ^ i| ≤ (S : ℤ) * x ^ (m - 1) := by
      calc |∑ i ∈ Finset.range m, P.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range m, |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range m, ((P.coeff i).natAbs : ℤ) * x ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (pow_nonneg hx_nonneg i)]
        _ ≤ ∑ i ∈ Finset.range m, ((P.coeff i).natAbs : ℤ) * x ^ (m - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ m - 1 := by
              have := Finset.mem_range.mp hi
              omega
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by linarith : (1 : ℤ) ≤ x) hi_le) (Nat.cast_nonneg _)
        _ = (S : ℤ) * x ^ (m - 1) := by
            simp [S, Finset.sum_mul]
    have hlow_gt : -((S : ℤ) * x ^ (m - 1)) ≤ ∑ i ∈ Finset.range m, P.coeff i * x ^ i :=
      neg_le_of_abs_le hlow_abs
    have hlead_ge : x ^ m ≤ P.coeff m * x ^ m := by
      have hlead1 : 1 ≤ P.coeff m := hP
      simpa using mul_le_mul_of_nonneg_right hlead1 (pow_nonneg hx_nonneg m)
    have hxm_split : x ^ m = x * x ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    have hstrict : (S : ℤ) * x ^ (m - 1) < x ^ m := by
      rw [hxm_split]
      exact mul_lt_mul_of_pos_right hx_gt_S (pow_pos hx_pos (m - 1))
    linarith

private theorem exists_gt_pos_of_rational_genFun {t : ℕ → ℕ} {A B : ℤ[X]} {d : ℕ} (ht : t ≠ 0)
    (hAdeg : A.degree < (d : WithBot ℕ)) (hBdeg : B.degree = (d : WithBot ℕ))
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧)) (n : ℕ) :
    ∃ k : ℕ, n < k ∧ 0 < t k := by
  by_contra! hzero
  let P : ℤ[X] := ∑ m ∈ Finset.range (n + 1), Polynomial.C (t m : ℤ) * Polynomial.X ^ m
  have hmk_eq : PowerSeries.mk (fun m ↦ (t m : ℤ)) = (P : ℤ⟦X⟧) := by
    ext m
    rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, partialSumPoly_coeff]
    by_cases hmn : m ≤ n
    · rw [ite_eq_left hmn]
    · rw [ite_eq_right hmn]
      have htm : t m = 0 := Nat.eq_zero_of_le_zero (hzero m (not_le.mp hmn))
      simp [htm]
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply ht
    funext m
    have hm := congrArg (PowerSeries.coeff m) hmk_eq
    rw [hP0, Polynomial.coe_zero, PowerSeries.coeff_mk, map_zero] at hm
    exact Int.ofNat_eq_zero.mp hm
  have hBP_eq_A : B * P = A := by
    have hps : ((B * P : ℤ[X]) : ℤ⟦X⟧) = (A : ℤ⟦X⟧) := by
      rw [Polynomial.coe_mul, ← hmk_eq, hgen]
    ext m
    have hm := congrArg (PowerSeries.coeff m) hps
    rwa [Polynomial.coeff_coe, Polynomial.coeff_coe] at hm
  have hdeg_ge : (d : WithBot ℕ) ≤ A.degree := by
    rw [← hBP_eq_A, degree_mul, hBdeg]
    have hP_deg_nonneg : (0 : WithBot ℕ) ≤ P.degree := zero_le_degree_iff.mpr hP_ne
    exact le_add_of_nonneg_right hP_deg_nonneg
  exact (not_le_of_gt hAdeg) hdeg_ge

private theorem eval_reflect_mul_pow_inv_real {P : ℤ[X]} {d : ℕ} (hP : P.natDegree ≤ d) {y : ℝ}
    (hy : y ≠ 0) :
    Polynomial.eval y ((Polynomial.reflect d P).map (Int.castRingHom ℝ)) * (y⁻¹) ^ d =
      Polynomial.eval y⁻¹ (P.map (Int.castRingHom ℝ)) := by
  let _ : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have hinv : (⅟(y⁻¹) : ℝ) = y := by
    change (y⁻¹)⁻¹ = y
    exact inv_inv y
  have hrefl := Polynomial.eval₂_reflect_mul_pow (Int.castRingHom ℝ) (y⁻¹) d P hP
  rw [hinv] at hrefl
  simpa [Polynomial.eval_map] using hrefl

/-- **Rational generating-function div-mod representation.** If `t : ℕ → ℕ` is a nonzero sequence
whose generating function satisfies `(B : ℤ⟦X⟧) * PowerSeries.mk (t ·) = (A : ℤ⟦X⟧)` with
`0 < B.coeff 0` and `A.degree < B.degree = d`, then there exists `c₀ ≥ 8` such that for every
`c ≥ c₀` and `n ≥ 1`:
1. `0 < (reflect d A).eval (c ^ n)` and `0 < (reflect d B).eval (c ^ n)`,
2. `(reflect d B).eval (c ^ n)` does not divide `c ^ (n ^ 2) * (reflect d A).eval (c ^ n)`, and
3. `(t n : ℤ) = ⌊(c ^ (n ^ 2) * (reflect d A).eval (c ^ n) : ℚ) / (reflect d B).eval (c ^ n)⌋ %
   c ^ n`. -/
theorem exists_divMod_of_rational_genFun {t : ℕ → ℕ} {A B : ℤ[X]} {d : ℕ} (ht : t ≠ 0)
    (hB0 : 0 < B.coeff 0) (hAdeg : A.degree < (d : WithBot ℕ))
    (hBdeg : B.degree = (d : WithBot ℕ))
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧)) :
    ∃ c₀ : ℕ, 8 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ n : ℕ, 1 ≤ n →
      0 < Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d A) ∧
      0 < Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d B) ∧
      ¬ (Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d B) ∣
          (c : ℤ) ^ (n ^ 2) * Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d A)) ∧
      (t n : ℤ) =
        ⌊(((c : ℤ) ^ (n ^ 2) * Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d A) : ℤ) : ℚ) /
          ((Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d B) : ℤ) : ℚ)⌋ %
          (c : ℤ) ^ n := by
  have hleadA := leadingCoeff_reflect_pos_of_genFun ht hB0 hAdeg hgen
  have hleadB := leadingCoeff_reflect_denom_pos hB0 hBdeg
  obtain ⟨xA, _, hxA⟩ := exists_eval_pow_pos_of_leadingCoeff_pos hleadA
  obtain ⟨xB, _, hxB⟩ := exists_eval_pow_pos_of_leadingCoeff_pos hleadB
  obtain ⟨g, hg1, hbound⟩ :=
    exists_norm_lt_pow_succ_of_isCFinite (isCFinite_complex_of_genFun hB0 hgen)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hR_bound : ENNReal.ofReal (g : ℝ)⁻¹ ≤ genFunRadius t := by
    refine le_genFunRadius_of_bound (C := (g : ℝ)) (B := (g : ℝ)) hg_pos fun k ↦ ?_
    have hk := hbound k
    rw [Complex.norm_natCast, pow_succ'] at hk
    exact hk.le
  let c₀ : ℕ := max (max 8 (g ^ 6 + 1)) (max xA xB)
  have hc₀8 : 8 ≤ c₀ := (le_max_left 8 _).trans (le_max_left _ _)
  have hc₀g : g ^ 6 + 1 ≤ c₀ := (le_max_right 8 _).trans (le_max_left _ _)
  have hc₀A : xA ≤ c₀ := (le_max_left xA xB).trans (le_max_right _ _)
  have hc₀B : xB ≤ c₀ := (le_max_right xA xB).trans (le_max_right _ _)
  have hA_natDeg : A.natDegree ≤ d := natDegree_le_of_degree_le hAdeg.le
  have hB_natDeg : B.natDegree ≤ d := (natDegree_eq_of_degree_eq_some hBdeg).le
  refine ⟨c₀, hc₀8, fun c hc n hn ↦ ?_⟩
  have hc8 : 8 ≤ c := hc₀8.trans hc
  have hc1 : 1 ≤ c := le_trans (by decide : 1 ≤ 8) hc8
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hA_pos : 0 < Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d A) :=
    hxA c (hc₀A.trans hc) n hn
  have hB_pos : 0 < Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d B) :=
    hxB c (hc₀B.trans hc) n hn
  have hc_gt_g : (g : ℝ) < (c : ℝ) := by
    have hg_le_g6 : g ≤ g ^ 6 := Nat.le_self_pow (by decide) g
    have hlt_nat : g < c := lt_of_le_of_lt hg_le_g6 (Nat.lt_of_succ_le (hc₀g.trans hc))
    exact_mod_cast hlt_nat
  have hR_c : (c : ENNReal)⁻¹ < genFunRadius t := by
    have hlt_inv : (c : ℝ)⁻¹ < (g : ℝ)⁻¹ := inv_strictAnti₀ hg_pos hc_gt_g
    have heq_c : (c : ENNReal)⁻¹ = ENNReal.ofReal (c : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_natCast]
    rw [heq_c]
    exact ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hg_pos)).mpr hlt_inv).trans_le hR_bound
  have hR_cn : ENNReal.ofReal |(((c : ℝ) ^ n)⁻¹)| < genFunRadius t := by
    have hpow_pos : (0 : ℝ) < (c : ℝ) ^ n := pow_pos hc_pos n
    rw [abs_of_pos (inv_pos.mpr hpow_pos), ENNReal.ofReal_inv_of_pos hpow_pos,
      ENNReal.ofReal_pow hc_pos.le n, ENNReal.ofReal_natCast]
    have hc1_enn : (1 : ENNReal) ≤ (c : ENNReal) := by exact_mod_cast hc1
    have hpow_ge : (c : ENNReal) ^ 1 ≤ (c : ENNReal) ^ n := pow_le_pow_right' hc1_enn hn
    rw [pow_one] at hpow_ge
    exact (ENNReal.inv_le_inv.mpr hpow_ge).trans_lt hR_c
  have ht_rpow : ∀ k : ℕ, 1 ≤ k → (t k : ℝ) < (c : ℝ) ^ ((k : ℝ) / 3) := by
    intro k hk
    have hk_bound := hbound k
    rw [Complex.norm_natCast] at hk_bound
    have hg_real : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
    have h2k : k + 1 ≤ 2 * k := by omega
    have hstep1 : (t k : ℝ) < ((g ^ 2 : ℕ) : ℝ) ^ k := by
      rw [Nat.cast_pow, ← pow_mul]
      exact hk_bound.trans_le (pow_le_pow_right₀ hg_real h2k)
    have hg6_lt_c : ((g ^ 6 : ℕ) : ℝ) ≤ (c : ℝ) := by
      have : g ^ 6 ≤ c := le_trans (Nat.le_succ _) (hc₀g.trans hc)
      exact_mod_cast this
    have hg2_le_rpow : ((g ^ 2 : ℕ) : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : (((g ^ 2 : ℕ) : ℝ)) = (((g ^ 6 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := by
        rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (g : ℝ) 6,
          ← Real.rpow_mul (Nat.cast_nonneg g)]
        have h63 : ((6 : ℕ) : ℝ) * ((1 : ℝ) / 3) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h63, Real.rpow_natCast]
      rw [h1]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hg6_lt_c (by positivity)
    have hrpow_k : ((c : ℝ) ^ ((1 : ℝ) / 3)) ^ k = (c : ℝ) ^ ((k : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hc_pos.le]
      congr 1
      ring
    calc (t k : ℝ) < ((g ^ 2 : ℕ) : ℝ) ^ k := hstep1
      _ ≤ ((c : ℝ) ^ ((1 : ℝ) / 3)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hg2_le_rpow k
      _ = (c : ℝ) ^ ((k : ℝ) / 3) := hrpow_k
  have hextract := nat_eq_floor_mul_genFunEval_emod_of_lt_rpow_div_three hc8 hR_c ht_rpow hn
  set A_raw : ℤ := Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d A)
  set A_n : ℤ := (c : ℤ) ^ (n ^ 2) * A_raw
  set B_n : ℤ := Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect d B)
  have hy_ne : ((c : ℝ) ^ n) ≠ 0 := pow_ne_zero n hc_pos.ne'
  have heval_int_cast (Q : ℤ[X]) :
      ((Polynomial.eval ((c : ℤ) ^ n) Q : ℤ) : ℝ) =
        Polynomial.eval ((c : ℝ) ^ n) (Q.map (Int.castRingHom ℝ)) := by
    have hmap := Polynomial.eval_map_apply (Int.castRingHom ℝ) (p := Q) ((c : ℤ) ^ n)
    simpa [eq_intCast] using hmap.symm
  have heval_A_int : (A_raw : ℝ) =
      Polynomial.eval ((c : ℝ) ^ n) ((Polynomial.reflect d A).map (Int.castRingHom ℝ)) :=
    heval_int_cast (Polynomial.reflect d A)
  have heval_B_int : (B_n : ℝ) =
      Polynomial.eval ((c : ℝ) ^ n) ((Polynomial.reflect d B).map (Int.castRingHom ℝ)) :=
    heval_int_cast (Polynomial.reflect d B)
  have hquot_real : ((((A_n : ℚ) / (B_n : ℚ) : ℚ) : ℝ)) =
      (c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹) := by
    have hBn_ne_real : (B_n : ℝ) ≠ 0 := by exact_mod_cast hB_pos.ne'
    have hgen_eval := eval_mul_genFunEval_eq_of_lt_genFunRadius hgen hR_cn
    have hrefl_A := eval_reflect_mul_pow_inv_real hA_natDeg hy_ne
    have hrefl_B := eval_reflect_mul_pow_inv_real hB_natDeg hy_ne
    rw [← heval_A_int] at hrefl_A
    rw [← heval_B_int] at hrefl_B
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hBn_ne_real]
    have hAn_cast : (A_n : ℝ) = (c : ℝ) ^ (n ^ 2) * (A_raw : ℝ) := by
      simp [A_n]
    have hinv_d_ne : ((((c : ℝ) ^ n)⁻¹) ^ d) ≠ 0 := pow_ne_zero d (inv_ne_zero hy_ne)
    apply mul_right_cancel₀ hinv_d_ne
    calc (A_n : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ d
        = (c : ℝ) ^ (n ^ 2) * ((A_raw : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ d) := by rw [hAn_cast]; ring
      _ = (c : ℝ) ^ (n ^ 2) * Polynomial.eval (((c : ℝ) ^ n)⁻¹) (A.map (Int.castRingHom ℝ)) := by
            rw [hrefl_A]
      _ = (c : ℝ) ^ (n ^ 2) *
            (Polynomial.eval (((c : ℝ) ^ n)⁻¹) (B.map (Int.castRingHom ℝ)) *
              genFunEval t (((c : ℝ) ^ n)⁻¹)) := by rw [← hgen_eval]
      _ = (c : ℝ) ^ (n ^ 2) *
            (((B_n : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ d) * genFunEval t (((c : ℝ) ^ n)⁻¹)) := by
            rw [← hrefl_B]
      _ = (c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹) * (B_n : ℝ) *
            (((c : ℝ) ^ n)⁻¹) ^ d := by ring
  have hfloor_eq : ⌊(A_n : ℚ) / (B_n : ℚ)⌋ =
      ⌊(c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹)⌋ := by
    rw [← hquot_real, Rat.floor_cast]
  have hndvd : ¬ (B_n ∣ A_n) := by
    rintro ⟨q, hq⟩
    have hq_real : (c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹) = (q : ℝ) := by
      have hBn_ne_rat : (B_n : ℚ) ≠ 0 := by exact_mod_cast hB_pos.ne'
      have hq_rat : (A_n : ℚ) / (B_n : ℚ) = (q : ℚ) := by
        rw [hq, Int.cast_mul, mul_div_cancel_left₀ _ hBn_ne_rat]
      rw [← hquot_real, hq_rat, Rat.cast_intCast]
    have hs := summable_genFun_of_lt_genFunRadius hR_cn
    have hsplit := hs.sum_add_tsum_nat_add (n + 1)
    let M_int : ℤ := ∑ k ∈ Finset.range (n + 1), (t k : ℤ) * (c : ℤ) ^ (n ^ 2 - n * k)
    have hfin_eq :
        (c : ℝ) ^ (n ^ 2) * ∑ k ∈ Finset.range (n + 1), (t k : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ k =
          (M_int : ℝ) := by
      simp only [M_int, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hnk : n * k ≤ n ^ 2 := by
        calc n * k ≤ n * n := Nat.mul_le_mul_left n hkn
          _ = n ^ 2 := (sq n).symm
      have hexp : n ^ 2 = (n ^ 2 - n * k) + n * k := (Nat.sub_add_cancel hnk).symm
      rw [inv_pow, ← pow_mul]
      calc (c : ℝ) ^ (n ^ 2) * ((t k : ℝ) * ((c : ℝ) ^ (n * k))⁻¹)
          = (t k : ℝ) * (((c : ℝ) ^ (n ^ 2 - n * k) * (c : ℝ) ^ (n * k)) *
              ((c : ℝ) ^ (n * k))⁻¹) := by rw [← pow_add, ← hexp]; ring
        _ = (t k : ℝ) * (c : ℝ) ^ (n ^ 2 - n * k) := by
            rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero (n * k) hc_pos.ne'), mul_one]
    have hpow_tail (j : ℕ) :
        (c : ℝ) ^ (n ^ 2) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j) = (((c : ℝ) ^ n)⁻¹) ^ (j + 1) := by
      have hexp : n + 1 + j = n + (j + 1) := by omega
      rw [hexp, pow_add, inv_pow, ← pow_mul, ← sq, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero (n ^ 2) hc_pos.ne'), one_mul]
    set tail_n : ℝ :=
      ∑' j : ℕ, (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1)
    have htail_eq :
        (c : ℝ) ^ (n ^ 2) *
            ∑' j : ℕ, (t (j + (n + 1)) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + (n + 1)) =
          tail_n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [add_comm j (n + 1)]
      calc (c : ℝ) ^ (n ^ 2) * ((t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j))
          = (t (n + 1 + j) : ℝ) * ((c : ℝ) ^ (n ^ 2) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j)) := by ring
        _ = (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) := by rw [hpow_tail j]
    have hsum_decomp :
        (c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹) = (M_int : ℝ) + tail_n := by
      rw [genFunEval_def, ← hsplit, mul_add, hfin_eq, htail_eq]
    have htail_summable :
        Summable (fun j : ℕ ↦ (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1)) := by
      have hshift : Summable (fun j : ℕ ↦
          (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j)) :=
        hs.comp_injective (add_right_injective (n + 1))
      refine (hshift.mul_left ((c : ℝ) ^ (n ^ 2))).congr fun j ↦ ?_
      calc (c : ℝ) ^ (n ^ 2) * ((t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j))
          = (t (n + 1 + j) : ℝ) * ((c : ℝ) ^ (n ^ 2) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j)) := by ring
        _ = (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) := by rw [hpow_tail j]
    obtain ⟨k₁, hk₁_gt, hk₁_pos⟩ := exists_gt_pos_of_rational_genFun ht hAdeg hBdeg hgen n
    set j₀ : ℕ := k₁ - (n + 1)
    have hj₀_eq : n + 1 + j₀ = k₁ := by omega
    have htail_pos : 0 < tail_n := by
      have hterm_pos :
          0 < (t (n + 1 + j₀) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j₀ + 1) := by
        rw [hj₀_eq]
        exact mul_pos (by exact_mod_cast hk₁_pos) (by positivity)
      exact hterm_pos.trans_le
        (htail_summable.le_tsum j₀ fun j _ ↦ by positivity)
    have htail_lt_one : tail_n < 1 := by
      set a : ℝ := (c : ℝ) ^ ((1 : ℝ) / 3)
      have ha_pow (m : ℕ) : a ^ m = (c : ℝ) ^ ((m : ℝ) / 3) := by
        rw [← Real.rpow_natCast a m, ← Real.rpow_mul hc_pos.le]; congr 1; ring
      have ha_cube : a ^ 3 = (c : ℝ) := by rw [ha_pow 3]; norm_num
      have ha_ge_two : (2 : ℝ) ≤ a := by
        by_contra! hlt
        have hcube_lt : a ^ 3 < (2 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ hlt (Real.rpow_nonneg hc_pos.le _) (by decide)
        have hc_r : (8 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc8
        linarith [ha_cube]
      have ha_pos : 0 < a := by linarith
      have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
      have hle_j (j : ℕ) :
          (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j := by
        have hk : (t (n + 1 + j) : ℝ) ≤ a ^ (n + 1 + j) := by
          rw [ha_pow]; exact (ht_rpow (n + 1 + j) (by omega)).le
        have hexp_le : (n + 1 + j) + (1 + 2 * j) ≤ 3 * n * (j + 1) := by
          have h1 : n + 2 ≤ 3 * n := by omega
          have h2 : 3 * j ≤ 3 * n * j := by
            calc 3 * j = 3 * 1 * j := by ring
              _ ≤ 3 * n * j := Nat.mul_le_mul_right j (Nat.mul_le_mul_left 3 hn)
          calc (n + 1 + j) + (1 + 2 * j) = (n + 2) + 3 * j := by ring
            _ ≤ 3 * n + 3 * n * j := add_le_add h1 h2
            _ = 3 * n * (j + 1) := by ring
        have hstep : a ^ (n + 1 + j) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) ≤ a⁻¹ * ((a ^ 2)⁻¹) ^ j := by
          rw [← ha_cube, ← pow_mul, inv_pow, ← pow_mul, ← div_eq_mul_inv,
            div_le_iff₀ (pow_pos ha_pos _)]
          have hinv_eq : (a⁻¹ * ((a ^ 2)⁻¹) ^ j) * a ^ (1 + 2 * j) = 1 := by
            rw [pow_add, pow_one, pow_mul, inv_pow]
            calc a⁻¹ * ((a ^ 2) ^ j)⁻¹ * (a * (a ^ 2) ^ j)
                = (a⁻¹ * a) * (((a ^ 2) ^ j)⁻¹ * (a ^ 2) ^ j) := by ring
              _ = 1 := by
                  rw [inv_mul_cancel₀ ha_pos.ne',
                    inv_mul_cancel₀ (pow_ne_zero j (pow_ne_zero 2 ha_pos.ne')), mul_one]
          calc a ^ (n + 1 + j)
              = a ^ (n + 1 + j) * ((a⁻¹ * ((a ^ 2)⁻¹) ^ j) * a ^ (1 + 2 * j)) := by
                  rw [hinv_eq, mul_one]
            _ = (a⁻¹ * ((a ^ 2)⁻¹) ^ j) * a ^ ((n + 1 + j) + (1 + 2 * j)) := by rw [pow_add]; ring
            _ ≤ (a⁻¹ * ((a ^ 2)⁻¹) ^ j) * a ^ (3 * n * (j + 1)) :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ (by linarith) hexp_le) (by positivity)
        have ha1 : a⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two ha_ge_two
        have ha2 : (a ^ 2)⁻¹ ≤ 1 / 4 := by
          rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by norm_num) (by nlinarith)
        exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans
          (hstep.trans (mul_le_mul ha1 (pow_le_pow_left₀ (by positivity) ha2 j)
            (by positivity) (by norm_num)))
      have hsum_le : tail_n ≤ ∑' j : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j :=
        htail_summable.tsum_le_tsum hle_j hgeom
      have hgeom_eq : (∑' j : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j) = 2 / 3 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
    have htail_int : ((q - M_int : ℤ) : ℝ) = tail_n := by
      push_cast; linarith [hq_real, hsum_decomp]
    have hgt0 : (0 : ℤ) < q - M_int := by exact_mod_cast (htail_int.symm ▸ htail_pos)
    have hlt1 : q - M_int < (1 : ℤ) := by exact_mod_cast (htail_int.symm ▸ htail_lt_one)
    omega
  refine ⟨hA_pos, hB_pos, hndvd, ?_⟩
  rw [hfloor_eq]
  exact hextract

/-! ### 3. The modular-arithmetic shortcut and double-remainder representations -/

private theorem eval_emod_modEq_coeff_zero (P : ℤ[X]) (C : ℤ) :
    P.eval C % C ≡ P.coeff 0 [ZMOD C] := by
  refine (Int.mod_modEq (P.eval C) C).trans ?_
  rw [eval_eq_sum_range]
  have h0 : 0 ∈ Finset.range (P.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.zero_lt_succ _)
  rw [← Finset.add_sum_erase _ _ h0, pow_zero, mul_one]
  suffices C ∣ ∑ i ∈ (Finset.range (P.natDegree + 1)).erase 0, P.coeff i * C ^ i by
    rcases this with ⟨k, hk⟩
    rw [hk]
    have hzero : C * k ≡ 0 [ZMOD C] := Int.modEq_zero_iff_dvd.mpr ⟨k, rfl⟩
    simpa only [add_zero] using hzero.add_left (P.coeff 0)
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hi_ne : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hi_ne
  refine dvd_mul_of_dvd_right ?_ _
  rw [← Nat.sub_add_cancel hi_pos, pow_succ]
  exact dvd_mul_left C (C ^ (i - 1))

/-- **General modular-arithmetic shortcut.** Suppose `t : ℕ → ℕ` is C-finite over `ℂ` and
`A_tilde, B_tilde : ℤ[X]` have positive leading coefficients, nonzero constant term
`B_tilde.coeff 0 ≠ 0`, and satisfy an eventual div-mod representation for all `e ≥ c₀` and `n ≥ 1`
with non-divisibility `¬ (B_tilde.eval (e ^ n) ∣ e ^ (n ^ 2) * A_tilde.eval (e ^ n))`. Then for
every `c : ℕ` there exists `e : ℕ` with `max c 2 ≤ e` such that the unified mod-mod formula holds
for all `n ≥ 1`. -/
theorem exists_ge_modMod_of_eventually_divMod {t : ℕ → ℕ}
    (ht : LinearRecurrence.IsCFinite (fun n ↦ (t n : ℂ)))
    {A_tilde B_tilde : ℤ[X]} (hA_lead : 0 < A_tilde.leadingCoeff)
    (hB_lead : 0 < B_tilde.leadingCoeff) (hB0 : B_tilde.coeff 0 ≠ 0)
    {c₀ : ℕ}
    (hndvd : ∀ e : ℕ, c₀ ≤ e → ∀ n : ℕ, 1 ≤ n →
      ¬ (B_tilde.eval ((e : ℤ) ^ n) ∣ (e : ℤ) ^ (n ^ 2) * A_tilde.eval ((e : ℤ) ^ n)))
    (hdivMod : ∀ e : ℕ, c₀ ≤ e → ∀ n : ℕ, 1 ≤ n →
      (t n : ℤ) =
        ⌊(((e : ℤ) ^ (n ^ 2) * A_tilde.eval ((e : ℤ) ^ n) : ℤ) : ℚ) /
          ((B_tilde.eval ((e : ℤ) ^ n) : ℤ) : ℚ)⌋ % (e : ℤ) ^ n)
    (c : ℕ) :
    ∃ e : ℕ, max c 2 ≤ e ∧ ∀ n : ℕ, 1 ≤ n →
      (t n : ℚ) =
        (-1 - (Int.sign (B_tilde.coeff 0) : ℚ)) / 2 +
          (1 / |((B_tilde.coeff 0 : ℤ) : ℚ)|) *
            (((((-Int.sign (B_tilde.coeff 0) * (e : ℤ) ^ (n ^ 2) *
                A_tilde.eval ((e : ℤ) ^ n)) % B_tilde.eval ((e : ℤ) ^ n)) %
                (e : ℤ) ^ n : ℤ) : ℚ)) := by
  obtain ⟨xA, _, hxA⟩ := exists_eval_pow_pos_of_leadingCoeff_pos hA_lead
  obtain ⟨xB, _, hxB⟩ := exists_eval_pow_pos_of_leadingCoeff_pos hB_lead
  set α : ℤ := B_tilde.coeff 0
  have hscaled_cfin : LinearRecurrence.IsCFinite (fun n ↦ ((2 * α.natAbs * t n : ℕ) : ℂ)) := by
    obtain ⟨E, hE⟩ := (LinearRecurrence.isCFinite_iff _).mp ht
    rw [LinearRecurrence.isCFinite_iff]
    refine ⟨E, fun m ↦ ?_⟩
    change (((2 * α.natAbs * t (m + E.order) : ℕ) : ℂ)) =
      ∑ i : Fin E.order, E.coeffs i * (((2 * α.natAbs * t (m + i) : ℕ) : ℂ))
    have hm := hE m
    change (t (m + E.order) : ℂ) = ∑ i : Fin E.order, E.coeffs i * (t (m + i) : ℂ) at hm
    push_cast
    calc (2 : ℂ) * (α.natAbs : ℂ) * (t (m + E.order) : ℂ)
        = (2 : ℂ) * (α.natAbs : ℂ) * ∑ i : Fin E.order, E.coeffs i * (t (m + i) : ℂ) := by rw [hm]
      _ = ∑ i : Fin E.order, E.coeffs i * ((2 : ℂ) * (α.natAbs : ℂ) * (t (m + i) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨g, hg1, hg_bound⟩ := exists_norm_lt_pow_succ_of_isCFinite hscaled_cfin
  have hg_nat : ∀ n : ℕ, 2 * α.natAbs * t n < g ^ (n + 1) := by
    intro n
    have hn := hg_bound n
    rw [Complex.norm_natCast] at hn
    exact_mod_cast hn
  let e : ℕ := max (max (max c 2) c₀) (max (max xA xB) (max (g ^ 2 + 1) (α.natAbs + 1)))
  have he_c2 : max c 2 ≤ e := (le_max_left _ _).trans (le_max_left _ _)
  have he_2 : 2 ≤ e := (le_max_right c 2).trans he_c2
  have he_c0 : c₀ ≤ e := (le_max_right _ _).trans (le_max_left _ _)
  have he_xA : xA ≤ e := (le_max_left xA xB).trans ((le_max_left _ _).trans (le_max_right _ _))
  have he_xB : xB ≤ e := (le_max_right xA xB).trans ((le_max_left _ _).trans (le_max_right _ _))
  have he_g2 : g ^ 2 + 1 ≤ e :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have he_α : α.natAbs + 1 ≤ e :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨e, he_c2, fun n hn ↦ ?_⟩
  set C_n : ℤ := (e : ℤ) ^ n
  set A_n : ℤ := (e : ℤ) ^ (n ^ 2) * A_tilde.eval C_n
  set B_n : ℤ := B_tilde.eval C_n
  have hCn_ge_two : 2 ≤ C_n := by
    have he2_int : (2 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he_2
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
      _ ≤ (e : ℤ) ^ 1 := pow_le_pow_left₀ (by decide) he2_int 1
      _ ≤ (e : ℤ) ^ n := pow_le_pow_right₀ (by linarith) hn
  have hAn_pos : 0 < A_n := by
    have he_pos : (0 : ℤ) < (e : ℤ) := by
      have : (2 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he_2
      linarith
    exact mul_pos (pow_pos he_pos (n ^ 2)) (hxA e he_xA n hn)
  have hBn_pos : 0 < B_n := hxB e he_xB n hn
  have hdvd_CA : C_n ∣ A_n := by
    have hn_le_sq : n ≤ n ^ 2 := by
      rw [sq]
      exact Nat.le_mul_self n
    have hpow_dvd : (e : ℤ) ^ n ∣ (e : ℤ) ^ (n ^ 2) := pow_dvd_pow (e : ℤ) hn_le_sq
    exact dvd_mul_of_dvd_left hpow_dvd _
  have hndvd_BA : ¬ (B_n ∣ A_n) := hndvd e he_c0 n hn
  have hBmod : B_n % C_n ≡ α [ZMOD C_n] := eval_emod_modEq_coeff_zero B_tilde C_n
  have hrep : (t n : ℤ) = ⌊(A_n : ℚ) / (B_n : ℚ)⌋ % C_n := hdivMod e he_c0 n hn
  have hbound_pos : |α| + |α| * (t n : ℤ) < C_n := by
    rcases eq_or_ne (t n) 0 with htn0 | htn0
    · rw [htn0, Nat.cast_zero, mul_zero, add_zero, Int.abs_eq_natAbs]
      have hα_lt_e : (α.natAbs : ℤ) < (e : ℤ) := by
        exact_mod_cast Nat.lt_of_succ_le he_α
      have he_le_Cn : (e : ℤ) ≤ C_n := by
        have he1 : (1 : ℤ) ≤ (e : ℤ) := by
          have : (2 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he_2
          linarith
        simpa [C_n] using pow_le_pow_right₀ he1 hn
      exact hα_lt_e.trans_le he_le_Cn
    · have htn1 : 1 ≤ t n := Nat.pos_of_ne_zero htn0
      have hle_two : α.natAbs + α.natAbs * t n ≤ 2 * α.natAbs * t n := by
        have hmul : α.natAbs ≤ α.natAbs * t n := by
          simpa using Nat.mul_le_mul_left α.natAbs htn1
        calc α.natAbs + α.natAbs * t n
            ≤ α.natAbs * t n + α.natAbs * t n := Nat.add_le_add_right hmul _
          _ = 2 * α.natAbs * t n := by ring
      have hlt_gn1 : 2 * α.natAbs * t n < g ^ (n + 1) := hg_nat n
      have hgn1_le_g2n : g ^ (n + 1) ≤ (g ^ 2) ^ n := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right hg1 (by omega)
      have hg2_lt_e : g ^ 2 < e := Nat.lt_of_succ_le he_g2
      have hg2n_le_en : (g ^ 2) ^ n ≤ e ^ n := Nat.pow_le_pow_left hg2_lt_e.le n
      have hnat_lt : α.natAbs + α.natAbs * t n < e ^ n :=
        (hle_two.trans_lt hlt_gn1).trans_le (hgn1_le_g2n.trans hg2n_le_en)
      have hint_lt : ((α.natAbs + α.natAbs * t n : ℕ) : ℤ) < ((e ^ n : ℕ) : ℤ) :=
        Int.ofNat_lt.mpr hnat_lt
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hint_lt
      rwa [Int.abs_eq_natAbs]
  rcases lt_trichotomy α 0 with hα_neg | hα_zero | hα_pos
  · have hsign : Int.sign α = -1 := Int.sign_eq_neg_one_of_neg hα_neg
    have hbound_neg : |α| * (⌊(A_n : ℚ) / (B_n : ℚ)⌋ % C_n) < C_n := by
      rw [← hrep]
      have h_abs_pos : 0 < |α| := abs_of_neg hα_neg ▸ neg_pos.mpr hα_neg
      linarith
    have hmod := emod_emod_eq_abs_mul_of_neg hAn_pos hBn_pos hCn_ge_two hdvd_CA hBmod hα_neg
      hbound_neg
    rw [← hrep] at hmod
    have hmod_rat : (((A_n % B_n) % C_n : ℤ) : ℚ) = |(α : ℚ)| * (t n : ℚ) := by
      have hcast := congrArg (Int.cast (R := ℚ)) hmod
      simpa [Int.cast_mul, Int.cast_abs] using hcast
    have hα_abs_rat_ne : |(α : ℚ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hB0)
    have hmul_eq : (-Int.sign α * (e : ℤ) ^ (n ^ 2) * A_tilde.eval C_n) = A_n := by
      rw [hsign]
      simp [A_n]
    rw [hmul_eq, hsign, hmod_rat]
    push_cast
    rw [one_div, inv_mul_cancel_left₀ hα_abs_rat_ne]
    ring
  · exact (hB0 hα_zero).elim
  · have hsign : Int.sign α = 1 := Int.sign_eq_one_of_pos hα_pos
    have hbound_p : α + α * (⌊(A_n : ℚ) / (B_n : ℚ)⌋ % C_n) < C_n := by
      rw [← hrep]
      have habs : |α| = α := abs_of_pos hα_pos
      rwa [habs] at hbound_pos
    have hmod := neg_emod_emod_eq_mul_one_add_of_pos hAn_pos hBn_pos hCn_ge_two hdvd_CA hndvd_BA
      hBmod hα_pos hbound_p
    rw [← hrep] at hmod
    have hmod_rat : ((((-A_n) % B_n) % C_n : ℤ) : ℚ) = (α : ℚ) * (1 + (t n : ℚ)) := by
      have hcast := congrArg (Int.cast (R := ℚ)) hmod
      simpa [Int.cast_mul, Int.cast_add] using hcast
    have hα_rat_pos : (0 : ℚ) < (α : ℚ) := by exact_mod_cast hα_pos
    have hmul_eq : (-Int.sign α * (e : ℤ) ^ (n ^ 2) * A_tilde.eval C_n) = -A_n := by
      rw [hsign]
      simp [A_n]
    rw [hmul_eq, hsign, abs_of_pos hα_rat_pos, hmod_rat]
    push_cast
    rw [one_div, inv_mul_cancel_left₀ hα_rat_pos.ne']
    ring

/-- **Double-remainder (`mod-mod`) representation for `(reflect d B).coeff 0 < 0`.** -/
theorem exists_modMod_of_coeff_zero_neg {t : ℕ → ℕ} {A B : ℤ[X]} {d : ℕ} (ht : t ≠ 0)
    (hB0 : 0 < B.coeff 0) (hAdeg : A.degree < (d : WithBot ℕ))
    (hBdeg : B.degree = (d : WithBot ℕ))
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧))
    (hα : (Polynomial.reflect d B).coeff 0 < 0) :
    ∃ e : ℕ, 2 ≤ e ∧ ∀ n : ℕ, 1 ≤ n →
      (t n : ℚ) =
        (1 / |(((Polynomial.reflect d B).coeff 0 : ℤ) : ℚ)|) *
          ((((((e : ℤ) ^ (n ^ 2) * Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect d A)) %
              Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect d B)) %
              (e : ℤ) ^ n : ℤ) : ℚ)) := by
  obtain ⟨c₀, _, hdiv⟩ := exists_divMod_of_rational_genFun ht hB0 hAdeg hBdeg hgen
  have hcfin := isCFinite_complex_of_genFun hB0 hgen
  have hleadA := leadingCoeff_reflect_pos_of_genFun ht hB0 hAdeg hgen
  have hleadB := leadingCoeff_reflect_denom_pos hB0 hBdeg
  obtain ⟨e, he, hform⟩ := exists_ge_modMod_of_eventually_divMod hcfin hleadA hleadB hα.ne
    (fun e he n hn ↦ (hdiv e he n hn).2.2.1) (fun e he n hn ↦ (hdiv e he n hn).2.2.2) 2
  refine ⟨e, (le_max_right 2 2).trans he, fun n hn ↦ ?_⟩
  have h := hform n hn
  have hsign : Int.sign ((Polynomial.reflect d B).coeff 0) = -1 :=
    Int.sign_eq_neg_one_of_neg hα
  rw [hsign] at h
  simpa [one_mul] using h

/-- **Double-remainder (`mod-mod`) representation for `0 < (Polynomial.reflect d B).coeff 0`.** -/
theorem exists_modMod_of_coeff_zero_pos {t : ℕ → ℕ} {A B : ℤ[X]} {d : ℕ} (ht : t ≠ 0)
    (hB0 : 0 < B.coeff 0) (hAdeg : A.degree < (d : WithBot ℕ))
    (hBdeg : B.degree = (d : WithBot ℕ))
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧))
    (hα : 0 < (Polynomial.reflect d B).coeff 0) :
    ∃ e : ℕ, 2 ≤ e ∧ ∀ n : ℕ, 1 ≤ n →
      (t n : ℚ) =
        -1 + (1 / (((Polynomial.reflect d B).coeff 0 : ℤ) : ℚ)) *
          (((((-(e : ℤ) ^ (n ^ 2) * Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect d A)) %
              Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect d B)) %
              (e : ℤ) ^ n : ℤ) : ℚ)) := by
  obtain ⟨c₀, _, hdiv⟩ := exists_divMod_of_rational_genFun ht hB0 hAdeg hBdeg hgen
  have hcfin := isCFinite_complex_of_genFun hB0 hgen
  have hleadA := leadingCoeff_reflect_pos_of_genFun ht hB0 hAdeg hgen
  have hleadB := leadingCoeff_reflect_denom_pos hB0 hBdeg
  obtain ⟨e, he, hform⟩ := exists_ge_modMod_of_eventually_divMod hcfin hleadA hleadB hα.ne'
    (fun e he n hn ↦ (hdiv e he n hn).2.2.1) (fun e he n hn ↦ (hdiv e he n hn).2.2.2) 2
  refine ⟨e, (le_max_right 2 2).trans he, fun n hn ↦ ?_⟩
  have h := hform n hn
  have hsign : Int.sign ((Polynomial.reflect d B).coeff 0) = 1 :=
    Int.sign_eq_one_of_pos hα
  have hα_rat : (0 : ℚ) < (((Polynomial.reflect d B).coeff 0 : ℤ) : ℚ) := by exact_mod_cast hα
  rw [hsign, abs_of_pos hα_rat] at h
  have hneg_mul :
      (-1 : ℤ) * (e : ℤ) ^ (n ^ 2) * Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect d A) =
        -(e : ℤ) ^ (n ^ 2) * Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect d A) := by ring
  rw [Int.cast_one, hneg_mul] at h
  linarith

/-- **Unified single-formula `mod-mod` representation.** For any nonzero `t : ℕ → ℕ` with rational
generating function `A / B` (`0 < B.coeff 0`, `A.degree < B.degree = d`,
`(reflect d B).coeff 0 ≠ 0`) and any `c : ℕ`, there exists `e ≥ c` such that the sign-unified
double-remainder formula holds for every `n ≥ 1`. -/
theorem exists_ge_modMod_one_formula {t : ℕ → ℕ} {A B : ℤ[X]} {d : ℕ} (ht : t ≠ 0)
    (hB0 : 0 < B.coeff 0) (hAdeg : A.degree < (d : WithBot ℕ))
    (hBdeg : B.degree = (d : WithBot ℕ))
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧))
    (hα : (Polynomial.reflect d B).coeff 0 ≠ 0) (c : ℕ) :
    ∃ e : ℕ, c ≤ e ∧ ∀ n : ℕ, 1 ≤ n →
      (t n : ℚ) =
        (-1 - (Int.sign ((Polynomial.reflect d B).coeff 0) : ℚ)) / 2 +
          (1 / |(((Polynomial.reflect d B).coeff 0 : ℤ) : ℚ)|) *
            (((((-Int.sign ((Polynomial.reflect d B).coeff 0) * (e : ℤ) ^ (n ^ 2) *
                Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect d A)) %
                Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect d B)) %
                (e : ℤ) ^ n : ℤ) : ℚ)) := by
  obtain ⟨c₀, _, hdiv⟩ := exists_divMod_of_rational_genFun ht hB0 hAdeg hBdeg hgen
  have hcfin := isCFinite_complex_of_genFun hB0 hgen
  have hleadA := leadingCoeff_reflect_pos_of_genFun ht hB0 hAdeg hgen
  have hleadB := leadingCoeff_reflect_denom_pos hB0 hBdeg
  obtain ⟨e, he, hform⟩ := exists_ge_modMod_of_eventually_divMod hcfin hleadA hleadB hα
    (fun e he n hn ↦ (hdiv e he n hn).2.2.1) (fun e he n hn ↦ (hdiv e he n hn).2.2.2) c
  exact ⟨e, (le_max_left c 2).trans he, hform⟩

/-! ### 4. Extension to arbitrary integer C-recursive sequences (Remark 3.1, `main.tex:249–252`) -/

private theorem geom_shift_powerSeries_mul (h : ℤ) :
    ((1 - Polynomial.C h * Polynomial.X : ℤ[X]) : ℤ⟦X⟧) *
        PowerSeries.mk (fun n ↦ h ^ (n + 1)) =
      ((Polynomial.C h : ℤ[X]) : ℤ⟦X⟧) := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, sub_mul, one_mul, mul_assoc, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rcases n with _ | m
  · simp [pow_one]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, Polynomial.coeff_C_succ, pow_succ']
    ring

/-- **Geometric-shift `mod-mod` representation for integer C-recursive sequences.** Given any
`t : ℕ → ℤ` with rational generating function `A / B` (`0 < B.coeff 0`,
`A.degree < B.degree = d`, `(reflect d B).coeff 0 ≠ 0`), there exist a shift base `h ≥ 1`, a
natural-number sequence `s : ℕ → ℕ`, and a modulus base `e ≥ 2` such that `|t n| < h ^ (n + 1)`,
`(s n : ℤ) = t n + h ^ (n + 1)`, `s` has rational generating function
`(A * (1 - C h * X) + C h * B) / (B * (1 - C h * X))` of denominator degree `d + 1` with nonzero
reflected constant term `-(h : ℤ) * (reflect d B).coeff 0`, and for all `n ≥ 1`, `t n` equals the
`mod-mod` representation of `s n` minus `h ^ (n + 1)`. -/
theorem exists_shift_pow_succ_modMod_of_int_genFun {t : ℕ → ℤ} {A B : ℤ[X]} {d : ℕ}
    (hB0 : 0 < B.coeff 0) (hAdeg : A.degree < (d : WithBot ℕ))
    (hBdeg : B.degree = (d : WithBot ℕ))
    (hgen : (B : ℤ⟦X⟧) * PowerSeries.mk t = (A : ℤ⟦X⟧))
    (hα : (Polynomial.reflect d B).coeff 0 ≠ 0) :
    ∃ (h : ℕ) (s : ℕ → ℕ) (e : ℕ),
      1 ≤ h ∧ 2 ≤ e ∧
      (∀ n : ℕ, |t n| < (h : ℤ) ^ (n + 1)) ∧
      (∀ n : ℕ, (s n : ℤ) = t n + (h : ℤ) ^ (n + 1)) ∧
      (((B * (1 - Polynomial.C (h : ℤ) * Polynomial.X) : ℤ[X]) : ℤ⟦X⟧) *
          PowerSeries.mk (fun n ↦ (s n : ℤ)) =
        ((A * (1 - Polynomial.C (h : ℤ) * Polynomial.X) +
            Polynomial.C (h : ℤ) * B : ℤ[X]) : ℤ⟦X⟧)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (t n : ℚ) =
          (-1 - (Int.sign ((Polynomial.reflect (d + 1)
              (B * (1 - Polynomial.C (h : ℤ) * Polynomial.X) : ℤ[X])).coeff 0) : ℚ)) / 2 +
            (1 / |(((Polynomial.reflect (d + 1)
                (B * (1 - Polynomial.C (h : ℤ) * Polynomial.X) : ℤ[X])).coeff 0 : ℤ) : ℚ)|) *
              (((((-Int.sign ((Polynomial.reflect (d + 1)
                    (B * (1 - Polynomial.C (h : ℤ) * Polynomial.X) : ℤ[X])).coeff 0) *
                  (e : ℤ) ^ (n ^ 2) *
                  Polynomial.eval ((e : ℤ) ^ n)
                    (Polynomial.reflect (d + 1)
                      (A * (1 - Polynomial.C (h : ℤ) * Polynomial.X) +
                        Polynomial.C (h : ℤ) * B : ℤ[X]))) %
                  Polynomial.eval ((e : ℤ) ^ n)
                    (Polynomial.reflect (d + 1)
                      (B * (1 - Polynomial.C (h : ℤ) * Polynomial.X) : ℤ[X]))) %
                  (e : ℤ) ^ n : ℤ) : ℚ)) - (h : ℚ) ^ (n + 1)) := by
  have hcfin_c := isCFinite_complex_of_int_genFun hB0.ne' hgen
  obtain ⟨h, hh1, hh_bound_c⟩ := exists_norm_lt_pow_succ_of_isCFinite hcfin_c
  have hh_abs : ∀ n : ℕ, |t n| < (h : ℤ) ^ (n + 1) := by
    intro n
    have hn := hh_bound_c n
    rw [Complex.norm_intCast, ← Int.cast_abs] at hn
    exact_mod_cast hn
  let s : ℕ → ℕ := fun n ↦ (t n + (h : ℤ) ^ (n + 1)).toNat
  have hs_pos : ∀ n : ℕ, 0 < t n + (h : ℤ) ^ (n + 1) := by
    intro n
    have hneg := neg_lt_of_abs_lt (hh_abs n)
    linarith
  have hs_cast : ∀ n : ℕ, (s n : ℤ) = t n + (h : ℤ) ^ (n + 1) :=
    fun n ↦ Int.toNat_of_nonneg (hs_pos n).le
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hs0_at_0 : s 0 = 0 := congrFun hs0 0
    have hc0 := hs_cast 0
    rw [hs0_at_0, Nat.cast_zero] at hc0
    linarith [hs_pos 0]
  set L : ℤ[X] := 1 - Polynomial.C (h : ℤ) * Polynomial.X
  set B_s : ℤ[X] := B * L
  set A_s : ℤ[X] := A * L + Polynomial.C (h : ℤ) * B
  have hh_int_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh1
  have hL_coeff0 : L.coeff 0 = 1 := by simp [L]
  have hL_coeff1 : L.coeff 1 = -(h : ℤ) := by
    simp [L, coeff_one]
  have hL_natDeg : L.natDegree ≤ 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk_ne1 : 1 ≠ k := by omega
    rw [coeff_sub, coeff_one, ite_eq_right hk0, coeff_C_mul, coeff_X, ite_eq_right hk_ne1,
      mul_zero, sub_zero]
  have hL_deg : L.degree = (1 : WithBot ℕ) := by
    refine le_antisymm (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hL_natDeg)) ?_
    have hL1_ne : L.coeff 1 ≠ 0 := by
      rw [hL_coeff1]
      exact neg_ne_zero.mpr hh_int_pos.ne'
    simpa using le_degree_of_ne_zero hL1_ne
  have hBs0 : 0 < B_s.coeff 0 := by
    rw [mul_coeff_zero, hL_coeff0, mul_one]
    exact hB0
  have hBs_deg : B_s.degree = ((d + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, hBdeg, hL_deg]
    rfl
  have hAs_deg : A_s.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_mul, hL_deg]
      rcases eq_or_ne A 0 with rfl | hA0
      · simp
      · obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp (mt degree_eq_bot.mp hA0)
        rw [← hk] at hAdeg ⊢
        have hkd : k < d := WithBot.coe_lt_coe.mp hAdeg
        change ((k + 1 : ℕ) : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ)
        exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_right hkd 1)
    · refine (degree_mul_le _ _).trans_lt ?_
      rw [degree_C hh_int_pos.ne', zero_add, hBdeg]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)
  have hB_natDeg : B.natDegree ≤ d := (natDegree_eq_of_degree_eq_some hBdeg).le
  have hBs_refl_coeff0 : (Polynomial.reflect (d + 1) B_s).coeff 0 ≠ 0 := by
    rw [Polynomial.reflect_mul B L hB_natDeg hL_natDeg, mul_coeff_zero]
    have hL_refl0 : (Polynomial.reflect 1 L).coeff 0 = -(h : ℤ) := by
      rw [coeff_reflect, revAt_zero]
      exact hL_coeff1
    rw [hL_refl0]
    exact mul_ne_zero hα (neg_ne_zero.mpr hh_int_pos.ne')
  have hs_gen : (B_s : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (s n : ℤ)) = (A_s : ℤ⟦X⟧) := by
    have hmk_split :
        PowerSeries.mk (fun n ↦ (s n : ℤ)) =
          PowerSeries.mk t + PowerSeries.mk (fun n ↦ (h : ℤ) ^ (n + 1)) := by
      ext n
      simp [hs_cast n]
    rw [hmk_split, Polynomial.coe_mul, mul_add]
    have hterm1 : ((B : ℤ⟦X⟧) * (L : ℤ⟦X⟧)) * PowerSeries.mk t = (A : ℤ⟦X⟧) * (L : ℤ⟦X⟧) := by
      calc ((B : ℤ⟦X⟧) * (L : ℤ⟦X⟧)) * PowerSeries.mk t
          = ((B : ℤ⟦X⟧) * PowerSeries.mk t) * (L : ℤ⟦X⟧) := by ring
        _ = (A : ℤ⟦X⟧) * (L : ℤ⟦X⟧) := by rw [hgen]
    have hterm2 :
        ((B : ℤ⟦X⟧) * (L : ℤ⟦X⟧)) * PowerSeries.mk (fun n ↦ (h : ℤ) ^ (n + 1)) =
          ((Polynomial.C (h : ℤ) : ℤ[X]) : ℤ⟦X⟧) * (B : ℤ⟦X⟧) := by
      calc ((B : ℤ⟦X⟧) * (L : ℤ⟦X⟧)) * PowerSeries.mk (fun n ↦ (h : ℤ) ^ (n + 1))
          = (B : ℤ⟦X⟧) * ((L : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (h : ℤ) ^ (n + 1))) := by
              rw [mul_assoc]
        _ = (B : ℤ⟦X⟧) * ((Polynomial.C (h : ℤ) : ℤ[X]) : ℤ⟦X⟧) := by
              rw [geom_shift_powerSeries_mul (h : ℤ)]
        _ = ((Polynomial.C (h : ℤ) : ℤ[X]) : ℤ⟦X⟧) * (B : ℤ⟦X⟧) := mul_comm _ _
    rw [hterm1, hterm2]
    simp [A_s, Polynomial.coe_add, Polynomial.coe_mul]
  obtain ⟨e, he2, hs_modMod⟩ :=
    exists_ge_modMod_one_formula hs_ne hBs0 hAs_deg hBs_deg hs_gen hBs_refl_coeff0 2
  refine ⟨h, s, e, hh1, he2, hh_abs, hs_cast, hs_gen, fun n hn ↦ ?_⟩
  have hsn := hs_modMod n hn
  have hrel_rat : (t n : ℚ) = (s n : ℚ) - (h : ℚ) ^ (n + 1) := by
    have hcast := congrArg (Int.cast (R := ℚ)) (hs_cast n)
    push_cast at hcast
    linarith
  rw [hrel_rat, hsn]

/-! ### 5. Intended-domain non-vacuity witnesses -/

private theorem degree_quadratic_int (a b : ℤ) (hb : b ≠ 0) :
    (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : ℤ[X]).degree =
      (2 : WithBot ℕ) := by
  set P : ℤ[X] := 1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
  have hnat : P.natDegree ≤ 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk1 : 1 ≠ k := by omega
    have hk2 : k ≠ 2 := by omega
    rw [coeff_add, coeff_add, coeff_one, ite_eq_right hk0, coeff_C_mul, coeff_X,
      ite_eq_right hk1, coeff_C_mul, coeff_X_pow, ite_eq_right hk2]
    ring
  refine le_antisymm (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hnat)) ?_
  have h2 : P.coeff 2 = b := by
    rw [coeff_add, coeff_add, coeff_one, ite_eq_right (by decide), coeff_C_mul, coeff_X,
      ite_eq_right (by decide), coeff_C_mul, coeff_X_pow, ite_eq_left rfl]
    ring
  exact le_degree_of_ne_zero (h2 ▸ hb)

private theorem reflect_two_quadratic (a b : ℤ) :
    Polynomial.reflect 2
        (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : ℤ[X]) =
      Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b := by
  have h1 : Polynomial.reflect 2 (1 : ℤ[X]) = Polynomial.X ^ 2 := Polynomial.reflect_one 2
  have h2 : Polynomial.reflect 2 (Polynomial.C a * Polynomial.X : ℤ[X]) =
      Polynomial.C a * Polynomial.X := by
    simpa using (Polynomial.reflect_C_mul_X_pow 2 1 (c := a))
  have h3 : Polynomial.reflect 2 (Polynomial.C b * Polynomial.X ^ 2 : ℤ[X]) = Polynomial.C b := by
    simpa using (Polynomial.reflect_C_mul_X_pow 2 2 (c := b))
  rw [Polynomial.reflect_add, Polynomial.reflect_add, h1, h2, h3]

private theorem reflect_two_X : Polynomial.reflect 2 (Polynomial.X : ℤ[X]) = Polynomial.X := by
  simpa using (Polynomial.reflect_monomial 2 1 (R := ℤ))

private theorem orderTwo_genFun_identity (p q : ℤ) :
    ((1 - Polynomial.C p * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : ℤ⟦X⟧) *
        PowerSeries.mk (LinearRecurrence.lucasU p q) =
      ((Polynomial.X : ℤ[X]) : ℤ⟦X⟧) := by
  let E : LinearRecurrence ℤ := LinearRecurrence.orderTwo p q
  have hsol := LinearRecurrence.isSolution_orderTwo_lucasU p q
  have hps := (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (LinearRecurrence.lucasU p q)).mp hsol
  have hdenom : E.denomPoly =
      1 - Polynomial.C p * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 := by
    rw [E.denomPoly_eq_reflect, LinearRecurrence.orderTwo_order,
      LinearRecurrence.charPoly_orderTwo]
    have hchar : (Polynomial.X ^ 2 - Polynomial.C p * Polynomial.X + Polynomial.C q : ℤ[X]) =
        Polynomial.reflect 2
          (1 + Polynomial.C (-p) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) := by
      rw [reflect_two_quadratic (-p) q, map_neg]
      ring
    rw [hchar, Polynomial.reflect_reflect, map_neg]
    ring
  have hnum : E.numeratorPoly (LinearRecurrence.lucasU p q) = Polynomial.X := by
    refine (E.eq_numeratorPoly_of_degree_lt ?_ ?_).symm
    · rw [LinearRecurrence.orderTwo_order, degree_X]
      decide
    · rw [hdenom]
      ext m
      rw [Polynomial.coeff_coe, PowerSeries.coeff_mul]
      rcases m with _ | _ | k
      · simp
      · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp [Finset.sum_range_succ]
      · have hps_k := congrArg (PowerSeries.coeff (k + 2)) hps
        rw [hdenom, PowerSeries.coeff_mul] at hps_k
        rw [hps_k, Polynomial.coeff_coe,
          E.coeff_numeratorPoly_of_le _ (by simp [E]), coeff_X, ite_eq_right (by omega)]
  rwa [hdenom, hnum] at hps

/-- Non-vacuity witness for `exists_modMod_of_coeff_zero_neg` on the Fibonacci sequence `Nat.fib`
with `A = X`, `B = 1 - X - X ^ 2`, and `d = 2` (`(reflect 2 B).coeff 0 = -1 < 0`). -/
theorem exists_modMod_fib :
    ∃ e : ℕ, 2 ≤ e ∧ ∀ n : ℕ, 1 ≤ n →
      (Nat.fib n : ℚ) =
        ((((((e : ℤ) ^ (n ^ 2) * (e : ℤ) ^ n) %
            ((e : ℤ) ^ (2 * n) - (e : ℤ) ^ n - 1)) %
            (e : ℤ) ^ n : ℤ) : ℚ)) := by
  let A : ℤ[X] := Polynomial.X
  let B : ℤ[X] := 1 - Polynomial.X - Polynomial.X ^ 2
  have hfib_ne : (Nat.fib : ℕ → ℕ) ≠ 0 := fun h ↦ Nat.one_ne_zero (congrFun h 1)
  have hB0 : 0 < B.coeff 0 := by simp [B]
  have hB_quad : B = 1 + Polynomial.C (-1 : ℤ) * Polynomial.X +
      Polynomial.C (-1 : ℤ) * Polynomial.X ^ 2 := by simp [B]; ring
  have hBdeg : B.degree = (2 : WithBot ℕ) :=
    hB_quad ▸ degree_quadratic_int (-1) (-1) (by decide)
  have hAdeg : A.degree < (2 : WithBot ℕ) := by rw [degree_X]; decide
  have hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (Nat.fib n : ℤ)) = (A : ℤ⟦X⟧) := by
    have h1 := orderTwo_genFun_identity 1 (-1)
    have hmk : PowerSeries.mk (LinearRecurrence.lucasU (1 : ℤ) (-1)) =
        PowerSeries.mk (fun n ↦ (Nat.fib n : ℤ)) := by
      ext n; simp [LinearRecurrence.lucasU_one_neg_one_eq_fib]
    have hB_eq : (1 - Polynomial.C (1 : ℤ) * Polynomial.X +
        Polynomial.C (-1 : ℤ) * Polynomial.X ^ 2 : ℤ[X]) = B := by simp [B]; ring
    rwa [hmk, hB_eq] at h1
  have hreflA : Polynomial.reflect 2 A = Polynomial.X := reflect_two_X
  have hreflB : Polynomial.reflect 2 B = Polynomial.X ^ 2 - Polynomial.X - 1 := by
    rw [hB_quad, reflect_two_quadratic (-1) (-1)]; simp; ring
  have hα_val : (Polynomial.reflect 2 B).coeff 0 = -1 := by rw [hreflB]; simp
  have hα : (Polynomial.reflect 2 B).coeff 0 < 0 := by rw [hα_val]; decide
  obtain ⟨e, he2, hmod⟩ := exists_modMod_of_coeff_zero_neg hfib_ne hB0 hAdeg hBdeg hgen hα
  refine ⟨e, he2, fun n hn ↦ ?_⟩
  have hn_eq := hmod n hn
  rw [hα_val, hreflA, hreflB] at hn_eq
  have hevalB :
      Polynomial.eval ((e : ℤ) ^ n) (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X]) =
        (e : ℤ) ^ (2 * n) - (e : ℤ) ^ n - 1 := by simp [← pow_mul, mul_comm 2 n]
  rw [Polynomial.eval_X, hevalB] at hn_eq
  simpa using hn_eq

/-- Non-vacuity witness for `exists_modMod_of_coeff_zero_pos` on the Mersenne sequence
`n ↦ 2 ^ n - 1` with `A = X`, `B = 1 - 3 * X + 2 * X ^ 2`, and `d = 2`
(`(reflect 2 B).coeff 0 = 2 > 0`). -/
theorem exists_modMod_mersenne :
    ∃ e : ℕ, 2 ≤ e ∧ ∀ n : ℕ, 1 ≤ n →
      ((2 ^ n - 1 : ℕ) : ℚ) =
        -1 + (1 / 2 : ℚ) *
          (((((-(e : ℤ) ^ (n ^ 2) * (e : ℤ) ^ n) %
              ((e : ℤ) ^ (2 * n) - 3 * (e : ℤ) ^ n + 2)) %
              (e : ℤ) ^ n : ℤ) : ℚ)) := by
  let t : ℕ → ℕ := fun n ↦ 2 ^ n - 1
  let A : ℤ[X] := Polynomial.X
  let B : ℤ[X] := 1 - 3 * Polynomial.X + 2 * Polynomial.X ^ 2
  have ht_ne : t ≠ 0 := fun h ↦ Nat.one_ne_zero (congrFun h 1)
  have ht_lucas : ∀ n : ℕ, (t n : ℤ) = LinearRecurrence.lucasU (3 : ℤ) 2 n := by
    intro n
    have hbinet := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (2 : ℤ) 1 n
    norm_num at hbinet
    have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    simp only [t, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hB0 : 0 < B.coeff 0 := by simp [B]
  have hB_quad : B = 1 + Polynomial.C (-3 : ℤ) * Polynomial.X +
      Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 := by simp [B]; ring
  have hBdeg : B.degree = (2 : WithBot ℕ) :=
    hB_quad ▸ degree_quadratic_int (-3) 2 (by decide)
  have hAdeg : A.degree < (2 : WithBot ℕ) := by rw [degree_X]; decide
  have hgen : (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧) := by
    have h1 := orderTwo_genFun_identity 3 2
    have hmk : PowerSeries.mk (LinearRecurrence.lucasU (3 : ℤ) 2) =
        PowerSeries.mk (fun n ↦ (t n : ℤ)) := by ext n; simp [ht_lucas n]
    have hB_eq : (1 - Polynomial.C (3 : ℤ) * Polynomial.X +
        Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 : ℤ[X]) = B := by simp [B]
    rwa [hmk, hB_eq] at h1
  have hreflA : Polynomial.reflect 2 A = Polynomial.X := reflect_two_X
  have hreflB : Polynomial.reflect 2 B = Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
    rw [hB_quad, reflect_two_quadratic (-3) 2]; simp; ring
  have hα_val : (Polynomial.reflect 2 B).coeff 0 = 2 := by rw [hreflB]; simp
  have hα : 0 < (Polynomial.reflect 2 B).coeff 0 := by rw [hα_val]; decide
  obtain ⟨e, he2, hmod⟩ := exists_modMod_of_coeff_zero_pos ht_ne hB0 hAdeg hBdeg hgen hα
  refine ⟨e, he2, fun n hn ↦ ?_⟩
  have hn_eq := hmod n hn
  rw [hα_val, hreflA, hreflB] at hn_eq
  have hevalB :
      Polynomial.eval ((e : ℤ) ^ n) (Polynomial.X ^ 2 - 3 * Polynomial.X + 2 : ℤ[X]) =
        (e : ℤ) ^ (2 * n) - 3 * (e : ℤ) ^ n + 2 := by simp [← pow_mul, mul_comm 2 n]
  rw [Polynomial.eval_X, hevalB] at hn_eq
  exact hn_eq

/-- Non-vacuity witness for `exists_shift_pow_succ_modMod_of_int_genFun` on the sign-changing
oscillating Lucas sequence `LinearRecurrence.lucasU (2 : ℤ) 3` (`U_0 = 0, U_1 = 1, U_2 = 2,
U_3 = 1, U_4 = -4, ...`), which takes both positive and negative integer values. -/
theorem exists_shift_pow_succ_modMod_lucasU_oscillating :
    let t : ℕ → ℤ := LinearRecurrence.lucasU (2 : ℤ) 3
    let A : ℤ[X] := Polynomial.X
    let B : ℤ[X] := 1 - 2 * Polynomial.X + 3 * Polynomial.X ^ 2
    t 1 > 0 ∧ t 4 < 0 ∧
      ∃ (h : ℕ) (s : ℕ → ℕ) (e : ℕ),
        1 ≤ h ∧ 2 ≤ e ∧
        (∀ n : ℕ, |t n| < (h : ℤ) ^ (n + 1)) ∧
        (∀ n : ℕ, (s n : ℤ) = t n + (h : ℤ) ^ (n + 1)) ∧
        (∀ n : ℕ, 1 ≤ n →
          (t n : ℚ) =
            (-1 - (Int.sign ((Polynomial.reflect 3
                (B * (1 - Polynomial.C (h : ℤ) * Polynomial.X) : ℤ[X])).coeff 0) : ℚ)) / 2 +
              (1 / |(((Polynomial.reflect 3
                  (B * (1 - Polynomial.C (h : ℤ) * Polynomial.X) : ℤ[X])).coeff 0 : ℤ) : ℚ)|) *
                (((((-Int.sign ((Polynomial.reflect 3
                      (B * (1 - Polynomial.C (h : ℤ) * Polynomial.X) : ℤ[X])).coeff 0) *
                    (e : ℤ) ^ (n ^ 2) *
                    Polynomial.eval ((e : ℤ) ^ n)
                      (Polynomial.reflect 3
                        (A * (1 - Polynomial.C (h : ℤ) * Polynomial.X) +
                          Polynomial.C (h : ℤ) * B : ℤ[X]))) %
                    Polynomial.eval ((e : ℤ) ^ n)
                      (Polynomial.reflect 3
                        (B * (1 - Polynomial.C (h : ℤ) * Polynomial.X) : ℤ[X]))) %
                    (e : ℤ) ^ n : ℤ) : ℚ)) - (h : ℚ) ^ (n + 1)) := by
  dsimp only
  let t : ℕ → ℤ := LinearRecurrence.lucasU (2 : ℤ) 3
  let A : ℤ[X] := Polynomial.X
  let B : ℤ[X] := 1 - 2 * Polynomial.X + 3 * Polynomial.X ^ 2
  have ht1 : t 1 > 0 := by simp [t]
  have ht4 : t 4 < 0 := by
    have h2 : t 2 = 2 := by change LinearRecurrence.lucasU (2 : ℤ) 3 (0 + 2) = 2; simp
    have h3 : t 3 = 1 := by
      change LinearRecurrence.lucasU (2 : ℤ) 3 (1 + 2) = 1
      rw [LinearRecurrence.lucasU_add_two]; change 2 * t 2 - 3 * t 1 = 1; rw [h2]; simp [t]
    have h4 : t 4 = -4 := by
      change LinearRecurrence.lucasU (2 : ℤ) 3 (2 + 2) = -4
      rw [LinearRecurrence.lucasU_add_two]; change 2 * t 3 - 3 * t 2 = -4; rw [h3, h2]; norm_num
    rw [h4]; decide
  have hB0 : 0 < B.coeff 0 := by simp [B]
  have hB_quad : B = 1 + Polynomial.C (-2 : ℤ) * Polynomial.X +
      Polynomial.C (3 : ℤ) * Polynomial.X ^ 2 := by simp [B]; ring
  have hBdeg : B.degree = (2 : WithBot ℕ) :=
    hB_quad ▸ degree_quadratic_int (-2) 3 (by decide)
  have hAdeg : A.degree < (2 : WithBot ℕ) := by rw [degree_X]; decide
  have hgen : (B : ℤ⟦X⟧) * PowerSeries.mk t = (A : ℤ⟦X⟧) := by
    have h1 := orderTwo_genFun_identity 2 3
    have hB_eq : (1 - Polynomial.C (2 : ℤ) * Polynomial.X +
        Polynomial.C (3 : ℤ) * Polynomial.X ^ 2 : ℤ[X]) = B := by simp [B]
    rwa [hB_eq] at h1
  have hα : (Polynomial.reflect 2 B).coeff 0 ≠ 0 := by
    rw [hB_quad, reflect_two_quadratic (-2) 3]; simp
  obtain ⟨h, s, e, hh1, he2, habs, hscast, _, hmod⟩ :=
    exists_shift_pow_succ_modMod_of_int_genFun hB0 hAdeg hBdeg hgen hα
  exact ⟨ht1, ht4, h, s, e, hh1, he2, habs, hscast, hmod⟩

/-- Necessity of `t ≠ 0` when `0 < (reflect d B).coeff 0` in Theorem 3.1 / Corollary 3.1:
for `t ≡ 0`, `A = 0`, `B = 1 + X`, `d = 1`, the div-mod formula holds for all `c ≥ 2, n ≥ 1` while
the `α_d > 0` mod-mod formula fails at `n = 1` for every `e`. -/
theorem theoApplication_zero_counterexample :
    let t : ℕ → ℕ := fun _ ↦ 0
    let A : ℤ[X] := 0
    let B : ℤ[X] := 1 + Polynomial.X
    0 < B.coeff 0 ∧ A.degree < (1 : WithBot ℕ) ∧ B.degree = (1 : WithBot ℕ) ∧
      (B : ℤ⟦X⟧) * PowerSeries.mk (fun n ↦ (t n : ℤ)) = (A : ℤ⟦X⟧) ∧
      0 < (Polynomial.reflect 1 B).coeff 0 ∧
      (∀ c : ℕ, 2 ≤ c → ∀ n : ℕ, 1 ≤ n →
        (t n : ℤ) = ⌊(((c : ℤ) ^ (n ^ 2) *
            Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect 1 A) : ℤ) : ℚ) /
            ((Polynomial.eval ((c : ℤ) ^ n) (Polynomial.reflect 1 B) : ℤ) : ℚ)⌋ %
          (c : ℤ) ^ n) ∧
      ¬ ∃ e : ℕ, ∀ n : ℕ, 1 ≤ n →
        (t n : ℚ) = -1 + (1 / (((Polynomial.reflect 1 B).coeff 0 : ℤ) : ℚ)) *
          ((((-(e : ℤ) ^ (n ^ 2) * Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect 1 A)) %
              Polynomial.eval ((e : ℤ) ^ n) (Polynomial.reflect 1 B)) %
              (e : ℤ) ^ n : ℤ) : ℚ) := by
  dsimp only
  have hBdeg : (1 + Polynomial.X : ℤ[X]).degree = (1 : WithBot ℕ) := by compute_degree!
  have hreflB : (Polynomial.reflect 1 (1 + Polynomial.X : ℤ[X])).coeff 0 = 1 := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_zero]
    simp [Polynomial.coeff_one, coeff_X]
  have hgen : ((1 + Polynomial.X : ℤ[X]) : ℤ⟦X⟧) *
      PowerSeries.mk (fun _ ↦ (0 : ℤ)) = ((0 : ℤ[X]) : ℤ⟦X⟧) := by
    have hmk : PowerSeries.mk (fun _ ↦ (0 : ℤ)) = 0 := by ext; simp
    simp [hmk]
  refine ⟨by simp, by simp, hBdeg, hgen, by omega, fun c _ n _ ↦ by simp, ?_⟩
  rintro ⟨e, he⟩; have h1 := he 1 le_rfl; simp at h1

end Papers.arxiv_2502_16928
