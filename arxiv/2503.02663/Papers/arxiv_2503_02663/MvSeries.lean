module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Serena and William J Buchanan,
   "Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions",
   arXiv:2503.02663 (2025-03-04), https://arxiv.org/abs/2503.02663.
   Original paper copyright (c) 2025 David Serena and William J Buchanan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Papers.arxiv_2503_02663.OrderedTrees

import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Multivariate Power Series Square Roots, Row-Finite Specializations, and Degree-15 Checks

This module provides shared formal-power-series infrastructure for the multivariate generating
function sections of David Serena and William J Buchanan, *Equivalence Classes Induced by Binary
Tree Isomorphism -- Generating Functions* (`arXiv:2503.02663v1`, `arXiv:2503.02663`), under
standard Lean axioms:

1. Verification of the displayed degree-`≤ 15` coefficient expansions of `G(s)` and `G(s)^2` in
   Section `\label{SIMPLEGEN}` (`main.tex` lines 274–285).
2. The canonical positive formal square root `mvPosSqrt` on `MvPowerSeries σ ℚ` (defined by
   substituting `f - 1` into `PowerSeries.posSqrt (1 + X)`), satisfying `(mvPosSqrt f)^2 = f` and
   `constantCoeff (mvPosSqrt f) = 1` whenever `constantCoeff f = 1`, together with quadratic branch
   selection.
3. Canonical injective ring homomorphisms `embedPolyPowerSeries` (`PowerSeries (Polynomial ℚ) →+*
   MvPowerSeries (Fin 2) ℚ`) and `embedMvPolyPowerSeries` (`PowerSeries (MvPolynomial (Fin 2) ℚ)
   →+* MvPowerSeries (Fin 3) ℚ`) via `MvPowerSeries.finSuccEquiv`, enabling exact formal
   evaluation of row-finite multivariate generating functions at nonzero parameter values such as
   `y = 1` and `y = 2`.

## Main declarations

* Degree-`≤ 15` expansions (Section 3.2):
  `Papers.arxiv_2503_02663.wedderburnEtherington_first16`,
  `Papers.arxiv_2503_02663.coeff_nonIsoBinaryTreeSeries_first16`,
  `Papers.arxiv_2503_02663.coeff_nonIsoBinaryTreeSeries_sq_first16`.
* Multivariate formal square root:
  `Papers.arxiv_2503_02663.mvPosSqrt`,
  `Papers.arxiv_2503_02663.constantCoeff_mvPosSqrt`,
  `Papers.arxiv_2503_02663.mvPosSqrt_sq`,
  `Papers.arxiv_2503_02663.eq_mvPosSqrt_of_sq_eq`,
  `Papers.arxiv_2503_02663.sub_eq_mvPosSqrt_of_sq_eq`.
* Row-finite bivariate and trivariate embeddings:
  `Papers.arxiv_2503_02663.embedPolyPowerSeries`,
  `Papers.arxiv_2503_02663.embedPolyPowerSeries_injective`,
  `Papers.arxiv_2503_02663.embedMvPolyPowerSeries`,
  `Papers.arxiv_2503_02663.embedMvPolyPowerSeries_injective`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`):
* Section 3.2 (lines 274–285): degree-`≤ 15` expansions of `G(s)` and `G(s)^2`.
* Sections 4, 5, and 6 (lines 554,
  585, 657–674, 910–914, 1283–1301): formal square roots and parameter specializations.
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Degree-`≤ 15` Expansions of `G(s)` and `G(s)^2` (`main.tex` lines 274–285) -/

section First16Coefficients

private def weNextVal (prev : List ℕ) : ℕ :=
  let m := prev.length
  let conv := (List.range m).foldl
    (fun acc k ↦ acc + (prev[m - 1 - k]?.getD 0) * (prev[k]?.getD 0)) 0
  if m <= 1 then 1
  else if m % 2 == 0 then conv / 2
  else (conv + (prev[m / 2]?.getD 0)) / 2

private def weList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let prev := weList n
    prev ++ [weNextVal prev]

private lemma weList_length (n : ℕ) : (weList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weList, ih]

private lemma foldl_add_eq_sum_range (f : ℕ → ℕ) (m init : ℕ) :
    (List.range m).foldl (fun acc k ↦ acc + f k) init = init + ∑ k ∈ Finset.range m, f k := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    omega

private lemma weList_getD_eq (N : ℕ) :
    ∀ k ≤ N, (weList N)[k]?.getD 0 = wedderburnEtherington k := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [weList, wedderburnEtherington_zero]
  | succ N ih =>
    intro k hk
    have hlen : (weList N).length = N + 1 := weList_length N
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simp only [weList]
      rw [List.getElem?_append_right (by omega), show N + 1 - (weList N).length = 0 by omega]
      simp only [List.getElem?_cons_zero, Option.getD_some, weNextVal, hlen]
      cases N with
      | zero =>
        simp [wedderburnEtherington_one]
      | succ M =>
        have hle : ¬ (M + 1 + 1 ≤ 1) := by omega
        simp only [hle, ↓reduceIte]
        rw [foldl_add_eq_sum_range, zero_add]
        have hsum :
            ∑ j ∈ Finset.range (M + 1 + 1),
              ((weList (M + 1))[M + 1 + 1 - 1 - j]?.getD 0) * ((weList (M + 1))[j]?.getD 0) =
            ∑ j ∈ Finset.range (M + 2),
              wedderburnEtherington (M + 1 - j) * wedderburnEtherington j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j < M + 2 := Finset.mem_range.mp hj
          rw [show M + 1 + 1 - 1 - j = M + 1 - j by omega, ih (M + 1 - j) (by omega),
            ih j (by omega)]
        rw [hsum]
        rcases Nat.even_or_odd (M + 2) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hmod : ((M + 1 + 1) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
          have hr1 : 1 ≤ r := by omega
          have hM2 : M + 2 = 2 * r := by omega
          have hM1 : M + 1 = 2 * r - 1 := by omega
          simp only [hmod, ↓reduceIte]
          rw [hM2, hM1]
          have hrec := two_mul_wedderburnEtherington_two_mul hr1
          omega
        · have hmod : ((M + 1 + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hr1 : 1 ≤ r := by omega
          have hM2 : M + 2 = 2 * r + 1 := by omega
          have hM1 : M + 1 = 2 * r := by omega
          have hdiv : (M + 1 + 1) / 2 = r := by omega
          simp only [hmod, Bool.false_eq_true, ↓reduceIte]
          rw [hdiv, ih r (by omega), hM2, hM1]
          have hrec := two_mul_wedderburnEtherington_two_mul_add_one hr1
          omega
    · simp only [weList]
      rw [List.getElem?_append_left (by omega)]
      exact ih k (by omega)

/-- First 16 Wedderburn-Etherington numbers `B_0, …, B_{15}`, matching the coefficients of `G(s)`
displayed in `main.tex` lines 274–277. -/
theorem wedderburnEtherington_first16 :
    (List.range 16).map wedderburnEtherington =
      [1, 1, 1, 2, 3, 6, 11, 23, 46, 98, 207, 451, 983, 2179, 4850, 10905] := by
  have heq :
      (List.range 16).map wedderburnEtherington =
        (List.range 16).map (fun k ↦ (weList 15)[k]?.getD 0) := by
    refine List.map_congr_left fun k hk ↦ ?_
    exact (weList_getD_eq 15 k (by have := List.mem_range.mp hk; omega)).symm
  rw [heq]
  decide

/-- First 16 coefficients of `G(s)` (`nonIsoBinaryTreeSeries`), matching `main.tex` lines
274–277. -/
theorem coeff_nonIsoBinaryTreeSeries_first16 :
    (List.range 16).map (fun n ↦ PowerSeries.coeff n nonIsoBinaryTreeSeries) =
      ([1, 1, 1, 2, 3, 6, 11, 23, 46, 98, 207, 451, 983, 2179, 4850, 10905] : List ℚ) := by
  have heq :
      (List.range 16).map (fun n ↦ PowerSeries.coeff n nonIsoBinaryTreeSeries) =
        ((List.range 16).map wedderburnEtherington).map (Nat.cast (R := ℚ)) := by
    rw [List.map_map]
    refine List.map_congr_left fun n _ ↦ ?_
    simp
  rw [heq, wedderburnEtherington_first16]
  norm_num

/-- First 16 coefficients of `G(s)^2` (`nonIsoBinaryTreeSeries ^ 2`), matching `main.tex` lines
281–284. -/
theorem coeff_nonIsoBinaryTreeSeries_sq_first16 :
    (List.range 16).map (fun n ↦ PowerSeries.coeff n (nonIsoBinaryTreeSeries ^ 2)) =
      ([1, 2, 3, 6, 11, 22, 44, 92, 193, 414, 896, 1966, 4347, 9700, 21787, 49262] : List ℚ) := by
  have hsq : ∀ n < 16,
      PowerSeries.coeff n (nonIsoBinaryTreeSeries ^ 2) =
        ((((List.range (n + 1)).foldl
          (fun acc k ↦ acc + ((weList 15)[k]?.getD 0) * ((weList 15)[n - k]?.getD 0)) 0) : ℕ) :
            ℚ) := by
    intro n hn
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      foldl_add_eq_sum_range, zero_add, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_nonIsoBinaryTreeSeries, coeff_nonIsoBinaryTreeSeries,
      weList_getD_eq 15 k (by omega), weList_getD_eq 15 (n - k) (by omega), Nat.cast_mul]
  have hlist :
      (List.range 16).map (fun n ↦ PowerSeries.coeff n (nonIsoBinaryTreeSeries ^ 2)) =
        ((List.range 16).map (fun n ↦
          (List.range (n + 1)).foldl
            (fun acc k ↦ acc + ((weList 15)[k]?.getD 0) * ((weList 15)[n - k]?.getD 0)) 0)).map
          (Nat.cast (R := ℚ)) := by
    rw [List.map_map]
    refine List.map_congr_left fun n hn ↦ hsq n (List.mem_range.mp hn)
  have hnat :
      (List.range 16).map (fun n ↦
        (List.range (n + 1)).foldl
          (fun acc k ↦ acc + ((weList 15)[k]?.getD 0) * ((weList 15)[n - k]?.getD 0)) 0) =
      [1, 2, 3, 6, 11, 22, 44, 92, 193, 414, 896, 1966, 4347, 9700, 21787, 49262] := by
    decide
  rw [hlist, hnat]
  norm_num

end First16Coefficients

/-! ### Positive Formal Square Root on `MvPowerSeries σ ℚ` -/

section MvPosSqrt

/-- Canonical positive formal square root of a multivariate formal power series `f` over `ℚ` with
constant coefficient `1`, defined by substituting `f - 1` into `PowerSeries.posSqrt (1 + X)`. -/
noncomputable def mvPosSqrt {σ : Type*} (f : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  (PowerSeries.posSqrt (1 + PowerSeries.X : PowerSeries ℚ)).subst (f - 1)

/-- Definitional unfolding of `mvPosSqrt`. -/
theorem mvPosSqrt_def {σ : Type*} (f : MvPowerSeries σ ℚ) :
    mvPosSqrt f = (PowerSeries.posSqrt (1 + PowerSeries.X : PowerSeries ℚ)).subst (f - 1) := by
  rfl

private lemma constantCoeff_sub_one_eq_zero {σ : Type*} {f : MvPowerSeries σ ℚ}
    (hf : MvPowerSeries.constantCoeff f = 1) :
    MvPowerSeries.constantCoeff (f - 1) = 0 := by
  rw [map_sub, hf, map_one, sub_self]

/-- When `constantCoeff f = 1`, `constantCoeff (mvPosSqrt f) = 1`. -/
@[simp, grind =]
theorem constantCoeff_mvPosSqrt {σ : Type*} {f : MvPowerSeries σ ℚ}
    (hf : MvPowerSeries.constantCoeff f = 1) :
    MvPowerSeries.constantCoeff (mvPosSqrt f) = 1 := by
  rw [mvPosSqrt_def,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_sub_one_eq_zero hf),
    PowerSeries.constantCoeff_posSqrt, map_one]

/-- When `constantCoeff f = 1`, `(mvPosSqrt f)^2 = f`. -/
@[simp, grind =]
theorem mvPosSqrt_sq {σ : Type*} {f : MvPowerSeries σ ℚ}
    (hf : MvPowerSeries.constantCoeff f = 1) :
    mvPosSqrt f ^ 2 = f := by
  have ha : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_sub_one_eq_zero hf)
  have hc1 : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by simp
  rw [mvPosSqrt_def, ← PowerSeries.subst_pow ha, PowerSeries.posSqrt_sq hc1,
    PowerSeries.subst_add ha, show (1 : PowerSeries ℚ) = PowerSeries.C 1 by rfl,
    PowerSeries.subst_C, PowerSeries.subst_X ha, map_one]
  ring

/-- Uniqueness of the constant-term-`1` formal square root in `MvPowerSeries σ ℚ`. -/
theorem eq_mvPosSqrt_of_sq_eq {σ : Type*} {f S : MvPowerSeries σ ℚ}
    (hS0 : MvPowerSeries.constantCoeff S = 1) (hS2 : S ^ 2 = f) :
    S = mvPosSqrt f := by
  have hf : MvPowerSeries.constantCoeff f = 1 := by
    rw [← hS2, map_pow, hS0, one_pow]
  have hdiff : (S - mvPosSqrt f) * (S + mvPosSqrt f) = 0 := by
    linear_combination hS2 - mvPosSqrt_sq hf
  have hsum_ne : S + mvPosSqrt f ≠ 0 := by
    intro hzero
    have hc := congrArg MvPowerSeries.constantCoeff hzero
    rw [map_add, hS0, constantCoeff_mvPosSqrt hf, map_zero] at hc
    norm_num at hc
  rcases mul_eq_zero.mp hdiff with hsub | hsum
  · exact sub_eq_zero.mp hsub
  · exact absurd hsum hsum_ne

/-- Branch selection for quadratic equations `(A - B)^2 = f` in `MvPowerSeries σ ℚ` when
`constantCoeff A = 1` and `constantCoeff B = 0`. -/
theorem sub_eq_mvPosSqrt_of_sq_eq {σ : Type*} {A B f : MvPowerSeries σ ℚ}
    (hA : MvPowerSeries.constantCoeff A = 1) (hB : MvPowerSeries.constantCoeff B = 0)
    (h : (A - B) ^ 2 = f) :
    A - B = mvPosSqrt f := by
  refine eq_mvPosSqrt_of_sq_eq ?_ h
  rw [map_sub, hA, hB, sub_zero]

end MvPosSqrt

/-! ### Row-Finite Bivariate and Trivariate Embeddings via `finSuccEquiv` -/

section RowFiniteEmbeddings

private noncomputable def polyToMvFin1 : Polynomial ℚ →+* MvPowerSeries (Fin 1) ℚ :=
  (Polynomial.aeval (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℚ)).toRingHom

private lemma coeff_polyToMvFin1 (p : Polynomial ℚ) (ℓ : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 ℓ) (polyToMvFin1 p) = p.coeff ℓ := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | monomial k a =>
    simp only [polyToMvFin1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MvPowerSeries.coeff_smul,
      Polynomial.coeff_monomial]
    rw [MvPowerSeries.coeff_X_pow]
    by_cases hk : k = ℓ
    · subst hk
      simp
    · have hne : Finsupp.single (0 : Fin 1) ℓ ≠ Finsupp.single 0 k := by
        intro h
        apply hk
        have h0 := Finsupp.ext_iff.mp h 0
        simpa using h0.symm
      simp [hk, hne]

private lemma polyToMvFin1_injective : Function.Injective polyToMvFin1 := by
  intro p q hpq
  ext ℓ
  rw [← coeff_polyToMvFin1 p ℓ, ← coeff_polyToMvFin1 q ℓ, hpq]

/-- Canonical ring homomorphism embedding `PowerSeries (Polynomial ℚ)` (`ℚ[y]⟦x⟧`) into
`MvPowerSeries (Fin 2) ℚ` (`ℚ⟦x, y⟧`), sending `PowerSeries.X ↦ X 0` and
`PowerSeries.C Polynomial.X ↦ X 1`. -/
noncomputable def embedPolyPowerSeries :
    PowerSeries (Polynomial ℚ) →+* MvPowerSeries (Fin 2) ℚ :=
  (MvPowerSeries.finSuccEquiv ℚ 1).symm.toRingHom.comp (PowerSeries.map polyToMvFin1)

/-- `embedPolyPowerSeries` is injective. -/
theorem embedPolyPowerSeries_injective : Function.Injective embedPolyPowerSeries := by
  refine (MvPowerSeries.finSuccEquiv ℚ 1).symm.injective.comp ?_
  intro F G hFG
  refine PowerSeries.ext fun n ↦ ?_
  have hn := congrArg (PowerSeries.coeff n) hFG
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hn
  exact polyToMvFin1_injective hn

/-- Coefficient formula for `embedPolyPowerSeries`. -/
theorem coeff_embedPolyPowerSeries (F : PowerSeries (Polynomial ℚ)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (embedPolyPowerSeries F) = (PowerSeries.coeff (d 0) F).coeff (d 1) := by
  have hd : (Finsupp.single (0 : Fin 1) (d 1)).cons (d 0) = d := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · rw [Finsupp.cons_succ, Fin.eq_zero j]
      simp
  have h1 :
      MvPowerSeries.coeff ((Finsupp.single (0 : Fin 1) (d 1)).cons (d 0))
          (embedPolyPowerSeries F) =
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (d 1))
          (PowerSeries.coeff (d 0)
            ((MvPowerSeries.finSuccEquiv ℚ 1)
              ((MvPowerSeries.finSuccEquiv ℚ 1).symm ((PowerSeries.map polyToMvFin1) F)))) :=
    (MvPowerSeries.coeff_coeff_finSuccEquiv _).symm
  conv_lhs => rw [← hd]
  rw [h1, AlgEquiv.apply_symm_apply, PowerSeries.coeff_map, coeff_polyToMvFin1]

@[simp, grind =]
theorem embedPolyPowerSeries_X :
    embedPolyPowerSeries PowerSeries.X = MvPowerSeries.X 0 := by
  ext d
  rw [coeff_embedPolyPowerSeries, PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  split_ifs with h0 heq heq
  · simp [heq]
  · have h1 : d 1 ≠ 0 := by
      intro h10
      apply heq
      ext i
      fin_cases i <;> simp [h0, h10]
    simp [Polynomial.coeff_one, h1]
  · exfalso
    exact h0 (by simpa using Finsupp.ext_iff.mp heq 0)
  · simp

@[simp, grind =]
theorem embedPolyPowerSeries_C_X :
    embedPolyPowerSeries (PowerSeries.C Polynomial.X) = MvPowerSeries.X 1 := by
  ext d
  rw [coeff_embedPolyPowerSeries, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
  split_ifs with h0 heq heq
  · have h1 : d 1 = 1 := by simpa using Finsupp.ext_iff.mp heq 1
    simp [h1]
  · have h1 : d 1 ≠ 1 := by
      intro h11
      apply heq
      ext i
      fin_cases i <;> simp [h0, h11]
    have h1' : ¬ (1 = d 1) := fun h ↦ h1 h.symm
    simp [Polynomial.coeff_X, h1']
  · exfalso
    exact h0 (by simpa using Finsupp.ext_iff.mp heq 0)
  · simp

@[simp, grind =]
theorem embedPolyPowerSeries_C_C (r : ℚ) :
    embedPolyPowerSeries (PowerSeries.C (Polynomial.C r)) = MvPowerSeries.C r := by
  ext d
  rw [coeff_embedPolyPowerSeries, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  split_ifs with h0 heq heq
  · have h1 : d 1 = 0 := by simpa using Finsupp.ext_iff.mp heq 1
    simp [h1]
  · have h1 : d 1 ≠ 0 := by
      intro h10
      apply heq
      ext i
      fin_cases i <;> simp [h0, h10]
    simp [Polynomial.coeff_C, h1]
  · exfalso
    exact h0 (by simpa using Finsupp.ext_iff.mp heq 0)
  · simp

private noncomputable def mvPolyFin2ToMv :
    MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) ℚ :=
  (MvPolynomial.aeval (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) ℚ)).toRingHom

private lemma coeff_mvPolyFin2ToMv (p : MvPolynomial (Fin 2) ℚ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (mvPolyFin2ToMv p) = p.coeff e := by
  have hcoe : mvPolyFin2ToMv p = (p : MvPowerSeries (Fin 2) ℚ) := by
    change MvPolynomial.aeval (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) ℚ) p =
      (p : MvPowerSeries (Fin 2) ℚ)
    rw [← MvPowerSeries.subst_coe, MvPowerSeries.subst_self, id_eq]
  rw [hcoe, MvPolynomial.coeff_coe]

/-- Canonical ring homomorphism embedding `PowerSeries (MvPolynomial (Fin 2) ℚ)` (`ℚ[y, z]⟦x⟧`)
into `MvPowerSeries (Fin 3) ℚ` (`ℚ⟦x, y, z⟧`). -/
noncomputable def embedMvPolyPowerSeries :
    PowerSeries (MvPolynomial (Fin 2) ℚ) →+* MvPowerSeries (Fin 3) ℚ :=
  (MvPowerSeries.finSuccEquiv ℚ 2).symm.toRingHom.comp (PowerSeries.map mvPolyFin2ToMv)

/-- Coefficient formula for `embedMvPolyPowerSeries`. -/
theorem coeff_embedMvPolyPowerSeries (F : PowerSeries (MvPolynomial (Fin 2) ℚ))
    (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (embedMvPolyPowerSeries F) =
      (PowerSeries.coeff (d 0) F).coeff (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)) := by
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)
  have hd : e.cons (d 0) = d := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [e]
    · rw [Finsupp.cons_succ]
      fin_cases j <;> simp [e]
  have h1 :
      MvPowerSeries.coeff (e.cons (d 0)) (embedMvPolyPowerSeries F) =
        MvPowerSeries.coeff e
          (PowerSeries.coeff (d 0)
            ((MvPowerSeries.finSuccEquiv ℚ 2)
              ((MvPowerSeries.finSuccEquiv ℚ 2).symm ((PowerSeries.map mvPolyFin2ToMv) F)))) :=
    (MvPowerSeries.coeff_coeff_finSuccEquiv _).symm
  conv_lhs => rw [← hd]
  rw [h1, AlgEquiv.apply_symm_apply, PowerSeries.coeff_map, coeff_mvPolyFin2ToMv]

/-- `embedMvPolyPowerSeries` is injective. -/
theorem embedMvPolyPowerSeries_injective : Function.Injective embedMvPolyPowerSeries := by
  intro F G hFG
  refine PowerSeries.ext fun n ↦ ?_
  refine MvPolynomial.ext _ _ fun e ↦ ?_
  have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
    ext j
    fin_cases j <;> simp
  let d : Fin 3 →₀ ℕ := e.cons n
  have hd0 : d 0 = n := by simp [d]
  have hd1 : d 1 = e 0 := by
    change e.cons n (0 : Fin 2).succ = e 0
    rw [Finsupp.cons_succ]
  have hd2 : d 2 = e 1 := by
    change e.cons n (1 : Fin 2).succ = e 1
    rw [Finsupp.cons_succ]
  have hc := congrArg (MvPowerSeries.coeff d) hFG
  rw [coeff_embedMvPolyPowerSeries, coeff_embedMvPolyPowerSeries, hd0, hd1, hd2, ← he] at hc
  exact hc

end RowFiniteEmbeddings

end Papers.arxiv_2503_02663
