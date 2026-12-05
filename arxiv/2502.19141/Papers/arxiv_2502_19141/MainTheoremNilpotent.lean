module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Reis, "Iterating additive polynomials
   over finite fields", arXiv:2502.19141, https://arxiv.org/abs/2502.19141, DOI:
   https://doi.org/10.1017/S0013091525000173. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2502_19141.Basic
public import Papers.arxiv_2502_19141.MainTheoremCore

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2502_19141.LinearDynamics

/-!
# Companion Polynomial, Nilpotence Criterion, Reversed Orbits, and Step-Function Growth

This module completes the formalization of Reis (arXiv:2502.19141) around the nilpotence
criterion for the companion polynomial $A_*$, proving all results under standard Lean axioms:
* `isNilpotent_additiveEvalAddEnd_iff`, `isNilpotent_additiveEvalAddEnd_iff_toZModLinearMap`,
  `isNilpotent_additiveEvalAddEnd_iff_dvd`: nilpotence characterizations for `additiveEvalAddEnd`.
* `exists_companionPoly`, `limitConstant_le_div_plateauMax_zero`,
  `companionPoly_limitConstant_le_and_eq_iff`, `theorem_main`: companion polynomial $A_* = R^{|K|}$
  with $A_* \circ A^{(s_0)} = \mathcal{S}_{M, r}$ ($r \ge 1$), the bound $c_A \le M / s_0$, the
  nilpotence criterion for equality (including arbitrary inseparable $A$), the closed formula for
  $s_A(n)$, and the full bundled main theorem.
* `periodicPts_eq_singleton_zero_of_isNilpotent`, `reversedOrbit`,
  `isNilpotent_iff_forall_dvd_iterate`, `reversedOrbit_subset_of_isNilpotent`: periodic points of
  nilpotent maps and inclusion of reversed orbits $A^{-\infty}(0) \subseteq A_*^{-\infty}(0)$.
* `stepFunction_preimage_card`, `limsup_plateauMax_div_succ_le`,
  `splittingDegIter_add_mem_of_le`: step-function preimage counts and $1/p$ limit, plateau ratio
  $\limsup_j s_j / s_{j+1} \le 1/p$, and $s_A(n + r) \in \{s_A(n), p \cdot s_A(n)\}$ for
  $r \le (p - 1) n$.
-/

@[expose] public section

namespace Papers.arxiv_2502_19141

open Polynomial

/-! ### 1. Nilpotence Equivalences for `additiveEvalAddEnd` -/

/-- Every element of `extField K M` has additive order dividing `ringChar K`. -/
theorem ringChar_nsmul_extField (K : Type*) [Field K] [Finite K] (M : ℕ) (x : extField K M) :
    ringChar K • x = 0 := Subtype.ext (by
  rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, IntermediateField.coe_zero,
    ← map_natCast (algebraMap K (AlgebraicClosure K)), CharP.cast_eq_zero, map_zero, zero_mul])

/-- An additive group endomorphism `f` of a `ZMod n`-module is nilpotent iff its induced
`ZMod n`-linear endomorphism is nilpotent. -/
theorem isNilpotent_toZModLinearMap_iff {M : Type*} [AddCommGroup M] (n : ℕ)
    [Module (ZMod n) M] (f : AddMonoid.End M) :
    IsNilpotent (f.toZModLinearMap n) ↔ IsNilpotent f := by
  have hpow : ∀ k : ℕ, ∀ x : M, ((f.toZModLinearMap n) ^ k) x = (f ^ k) x := fun k x ↦ by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ']; exact congrArg f (ih x)
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by ext x; rw [← hpow k x, hk]; rfl⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by ext x; rw [hpow k x, hk]; rfl⟩⟩

/-- `additiveEvalAddEnd K hA M` is nilpotent iff some positive iterate `A^{(n)}` vanishes
identically on `extField K M`. -/
theorem isNilpotent_additiveEvalAddEnd_iff {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (M : ℕ) :
    IsNilpotent (additiveEvalAddEnd K hA M) ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∀ x ∈ extField K M, aeval x (A.polyIterate n) = 0 := by
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k + 1, Nat.le_add_left 1 k, fun x hx ↦ ?_⟩
    have hk1 : ((additiveEvalAddEnd K hA M ^ (k + 1)) ⟨x, hx⟩ : AlgebraicClosure K) = 0 := by
      rw [pow_succ, hk, zero_mul]; rfl
    simpa only [coe_additiveEvalAddEnd_pow_apply] using hk1
  · rintro ⟨n, _, hn⟩; refine ⟨n, ?_⟩; ext x
    change ((additiveEvalAddEnd K hA M ^ n) x : AlgebraicClosure K) = 0
    rw [coe_additiveEvalAddEnd_pow_apply]; exact hn x.1 x.2

/-- Equivalence between nilpotence of `additiveEvalAddEnd K hA M` and its `ZMod (ringChar K)`-linear
lift for any `ZMod (ringChar K)`-module structure on `extField K M`. -/
theorem isNilpotent_additiveEvalAddEnd_iff_toZModLinearMap {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (M : ℕ)
    [Module (ZMod (ringChar K)) (extField K M)] :
    IsNilpotent ((additiveEvalAddEnd K hA M).toZModLinearMap (ringChar K)) ↔
      IsNilpotent (additiveEvalAddEnd K hA M) :=
  isNilpotent_toZModLinearMap_iff (ringChar K) (additiveEvalAddEnd K hA M)

/-- When `1 ≤ M`, `additiveEvalAddEnd K hA M` is nilpotent iff `frobeniusDiffPoly K M 0` divides
some positive iterate `A.polyIterate n`. -/
theorem isNilpotent_additiveEvalAddEnd_iff_dvd {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) {M : ℕ} (hM : 1 ≤ M) :
    IsNilpotent (additiveEvalAddEnd K hA M) ↔
      ∃ n : ℕ, 1 ≤ n ∧ frobeniusDiffPoly K M 0 ∣ A.polyIterate n := by
  rw [isNilpotent_additiveEvalAddEnd_iff]
  have hq1 : 1 < Nat.card K ^ M := one_lt_pow₀ Finite.one_lt_card (by omega)
  have hsep : (frobeniusDiffPoly K M 0).Separable :=
    (isAdditivePoly_frobeniusDiffPoly M 0).separable_iff_coeff_one_ne_zero.mpr (by
      rw [frobeniusDiffPoly_def, add_zero, pow_zero, pow_one, coeff_sub, coeff_X_pow, coeff_X]
      simp [hq1.ne])
  constructor <;> rintro ⟨n, hn, hP⟩ <;> refine ⟨n, hn, ?_⟩
  · by_cases hPn0 : A.polyIterate n = 0
    · simp [hPn0]
    · rw [← Polynomial.map_dvd_map' (algebraMap K (AlgebraicClosure K)),
        (IsAlgClosed.splits _).dvd_iff_roots_le_roots
          (map_ne_zero (frobeniusDiffPoly_ne_zero hM 0)) (map_ne_zero hPn0),
        Multiset.le_iff_subset (nodup_roots hsep.map)]
      intro x hx
      rw [mem_roots (map_ne_zero (frobeniusDiffPoly_ne_zero hM 0)), IsRoot.def,
        eval_map_algebraMap, frobeniusDiffPoly_def, add_zero, pow_zero, pow_one, map_sub,
        map_pow, aeval_X, sub_eq_zero] at hx
      rw [mem_roots (map_ne_zero hPn0), IsRoot.def, eval_map_algebraMap]
      exact hP x (mem_extField.mpr hx)
  · rcases hP with ⟨Q, hQ⟩; intro x hx
    have hS0 : aeval x (frobeniusDiffPoly K M 0) = 0 := by
      rw [frobeniusDiffPoly_def, add_zero, pow_zero, pow_one, map_sub, map_pow, aeval_X,
        mem_extField.mp hx, sub_self]
    rw [hQ, map_mul, hS0, zero_mul]

/-- When `1 ≤ M`, the `ZMod (ringChar K)`-linear lift of `additiveEvalAddEnd K hA M` is
nilpotent iff `frobeniusDiffPoly K M 0` divides some positive iterate `A.polyIterate n`. -/
theorem isNilpotent_toZModLinearMap_additiveEvalAddEnd_iff_dvd {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) {M : ℕ} (hM : 1 ≤ M)
    [Module (ZMod (ringChar K)) (extField K M)] :
    IsNilpotent ((additiveEvalAddEnd K hA M).toZModLinearMap (ringChar K)) ↔
      ∃ n : ℕ, 1 ≤ n ∧ frobeniusDiffPoly K M 0 ∣ A.polyIterate n :=
  (isNilpotent_additiveEvalAddEnd_iff_toZModLinearMap hA M).trans
    (isNilpotent_additiveEvalAddEnd_iff_dvd hA hM)

/-! ### 2. Companion Polynomial and Nilpotence Criterion -/

private lemma polyIterate_ne_zero_of_natDegree_pos {K : Type*} [Field K] {F : K[X]}
    (hF : 1 ≤ F.natDegree) (m : ℕ) : F.polyIterate m ≠ 0 := fun h0 ↦ by
  have hd := natDegree_polyIterate F m; rw [h0, natDegree_zero] at hd
  exact (Nat.one_le_pow m _ hF).not_gt (by omega)

private lemma polyIterate_dvd_of_eval_zero {K : Type*} [CommRing K] {F : K[X]}
    (h0 : F.eval 0 = 0) {j n : ℕ} (hjn : j ≤ n) : F.polyIterate j ∣ F.polyIterate n := by
  obtain ⟨Q, hQ⟩ : X ∣ F := by simpa using dvd_iff_isRoot.mpr h0
  induction hjn with
  | refl => exact dvd_refl _
  | @step m _ ih =>
    exact dvd_trans ih ⟨Q.comp (F.polyIterate m), by rw [polyIterate_succ]; nth_rw 1 [hQ]; simp⟩

private lemma comp_comm_polyIterate_left {K : Type*} [CommSemiring K] {P Q : K[X]}
    (hPQ : P.comp Q = Q.comp P) (k : ℕ) : (P.polyIterate k).comp Q = Q.comp (P.polyIterate k) := by
  induction k with
  | zero => simp only [polyIterate_zero, X_comp, comp_X]
  | succ k ih => rw [polyIterate_succ, comp_assoc, ih, ← comp_assoc, hPQ, comp_assoc]

private lemma polyIterate_comp_of_comm {K : Type*} [CommSemiring K] {P Q : K[X]}
    (hPQ : P.comp Q = Q.comp P) (k : ℕ) :
    (P.comp Q).polyIterate k = (P.polyIterate k).comp (Q.polyIterate k) := by
  induction k with
  | zero => simp only [polyIterate_zero, X_comp]
  | succ k ih =>
    rw [polyIterate_succ, ih, comp_assoc, ← comp_assoc Q, ← comp_comm_polyIterate_left hPQ k,
      comp_assoc, ← polyIterate_succ, ← comp_assoc, ← polyIterate_succ]

private lemma comp_right_cancel {K : Type*} [Field K] {A P Q : K[X]} (hAdeg : 1 ≤ A.natDegree)
    (h : P.comp A = Q.comp A) : P = Q := by
  by_contra hne
  have hsub : (P - Q).comp A = 0 := by rw [sub_comp, h, sub_self]
  rcases Nat.eq_zero_or_pos (P - Q).natDegree with h0 | hpos
  · obtain ⟨r, hr⟩ := natDegree_eq_zero.mp h0
    rw [← hr, C_comp] at hsub; exact sub_ne_zero.mpr hne (hr.symm.trans (C_eq_zero.mp hsub ▸ C_0))
  · have hdeg := (natDegree_comp (p := P - Q) (q := A)).symm.trans (by rw [hsub, natDegree_zero])
    exact absurd hdeg (Nat.mul_pos hpos hAdeg).ne'

private lemma comp_pow_natCard {K : Type*} [Field K] [Finite K] (F P : K[X]) :
    F.comp (P ^ Nat.card K) = (F.comp P) ^ Nat.card K := by
  let _ := Fintype.ofFinite K; have _ : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  obtain ⟨_, _, hcard⟩ := FiniteField.card K (ringChar K); rw [← Nat.card_eq_fintype_card] at hcard
  have hadd : ∀ u v : K[X], (u + v) ^ Nat.card K = u ^ Nat.card K + v ^ Nat.card K :=
    fun u v ↦ by rw [hcard, add_pow_char_pow]
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, hf, hg, add_comp, hadd]
  | monomial k a =>
    have ha : a ^ Nat.card K = a := by rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card a
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_comp, C_comp, pow_comp,
      X_comp, mul_pow, ← C_pow, ha, ← pow_mul, mul_comm (Nat.card K) k, pow_mul]

private lemma comp_pow_natCard_pow {K : Type*} [Field K] [Finite K] (m : ℕ) (F P : K[X]) :
    F.comp (P ^ Nat.card K ^ m) = (F.comp P) ^ Nat.card K ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, comp_pow_natCard, ih, ← pow_mul]

private lemma polyIterate_comp_pow_natCard_pow {K : Type*} [Field K] [Finite K]
    {A_star R : K[X]} (hA_star_eq : A_star = R ^ Nat.card K) (n m : ℕ) :
    (R.polyIterate m).comp (A_star.polyIterate n) ^ (Nat.card K ^ m) =
      A_star.polyIterate (n + m) := by
  induction m with
  | zero => simp [polyIterate_zero]
  | succ m ih =>
    calc (R.polyIterate (m + 1)).comp (A_star.polyIterate n) ^ (Nat.card K ^ (m + 1))
        = (R.comp ((R.polyIterate m).comp (A_star.polyIterate n)) ^ (Nat.card K ^ m)) ^
            Nat.card K := by rw [polyIterate_succ, comp_assoc, pow_succ, pow_mul]
      _ = (R.comp ((R.polyIterate m).comp (A_star.polyIterate n) ^ (Nat.card K ^ m))) ^
            Nat.card K := by rw [← comp_pow_natCard_pow]
      _ = (R.comp (A_star.polyIterate (n + m))) ^ Nat.card K := by rw [ih]
      _ = A_star.polyIterate (n + (m + 1)) := by
          rw [← pow_comp, ← hA_star_eq, ← Nat.add_assoc, ← polyIterate_succ]

private lemma pow_natCard_pow_dvd_polyIterate_add {K : Type*} [Field K] [Finite K]
    {A_star R : K[X]} (hR : IsAdditivePoly K R) (hA_star_eq : A_star = R ^ Nat.card K) (n m : ℕ) :
    (A_star.polyIterate n) ^ (Nat.card K ^ m) ∣ A_star.polyIterate (n + m) := by
  obtain ⟨Q, hQ⟩ : X ∣ R.polyIterate m := X_dvd_iff.mpr (hR.polyIterate m).coeff_zero_eq_zero
  rw [← polyIterate_comp_pow_natCard_pow hA_star_eq n m]
  exact pow_dvd_pow_of_dvd
    ⟨Q.comp (A_star.polyIterate n), by nth_rw 1 [hQ]; rw [mul_comp, X_comp, mul_comm]⟩ _

/-- For non-exceptional additive $A \in K[X]$, with $s_0 = \mathrm{plateauMax}\ K\ A\ 0$ and
$M = s_A(1)$, there exist additive $R$, $A_* = R^{|K|}$, and $r \ge 1$ such that
$A_* \circ A^{(s_0)} = \mathcal{S}_{M, r}$. -/
theorem exists_companionPoly {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) :
    ∃ A_star R : K[X], ∃ r : ℕ,
      1 ≤ r ∧ IsAdditivePoly K R ∧ A_star = R ^ Nat.card K ∧
        A_star.comp (A.polyIterate (plateauMax K A 0)) =
          frobeniusDiffPoly K (splittingDegIter K A 1) r := by
  set s₀ := plateauMax K A 0; set M := splittingDegIter K A 1
  have hM_pos : 1 ≤ M := splittingDeg_pos K (A.polyIterate 1)
  have hAs₀_ne : A.polyIterate s₀ ≠ 0 :=
    polyIterate_ne_zero_of_natDegree_pos (one_le_natDegree_of_not_exceptionalAdditive hA hne) s₀
  have hsp : ((A.polyIterate s₀).map (algebraMap K (extField K M))).Splits := by
    have hsp₀ := splits_extField_splittingDeg K (A.polyIterate s₀)
    have hMeq : splittingDegIter K A s₀ = M := by simpa using splittingDegIter_plateauMax hA hne 0
    rwa [← splittingDegIter_def, hMeq] at hsp₀
  obtain ⟨r₀, B, hB, hcomp⟩ := ((splits_extField_tfae_frobeniusDiffPoly (hA.polyIterate s₀)
    hAs₀_ne hM_pos).out 1 3).mp hsp
  refine ⟨B ^ Nat.card K, B, r₀ + 1, Nat.le_add_left 1 r₀, hB, rfl, ?_⟩
  rw [pow_comp, hcomp, frobeniusDiffPoly_eq_pow, ← pow_mul, ← pow_succ, ← frobeniusDiffPoly_eq_pow]

/-- For non-exceptional additive $A \in K[X]$,
`limitConstant K A ≤ splittingDegIter K A 1 / plateauMax K A 0`. -/
theorem limitConstant_le_div_plateauMax_zero {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) :
    limitConstant K A ≤ (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 := by
  refine (limitConstant_le_splittingRatio_plateauMax K A 0).trans_eq ?_
  rw [splittingRatio_def, splittingDegIter_plateauMax hA hne 0, pow_zero, mul_one]

private lemma comm_of_companion {K : Type*} [Field K] [Finite K] {A A_star : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) {r : ℕ}
    (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r) :
    A.comp A_star = A_star.comp A ∧
      (A.polyIterate (plateauMax K A 0)).comp A_star =
        A_star.comp (A.polyIterate (plateauMax K A 0)) := by
  set s₀ := plateauMax K A 0; set M := splittingDegIter K A 1
  have hAs₀_ne :=
    polyIterate_ne_zero_of_natDegree_pos (one_le_natDegree_of_not_exceptionalAdditive hA hne) s₀
  exact ⟨iterate_comp_comm_of_qLinearized_primeField hA (plateauMax_pos hA hne 0) rfl hAs₀_ne
      (isQLinearized_frobeniusDiffPoly M r) (coeff_frobeniusDiffPoly_mem_primeField M r) hcomp.symm,
    (comp_comm_of_qLinearized_primeField (hA.polyIterate s₀) hAs₀_ne
      (isQLinearized_frobeniusDiffPoly (K := K) M r)
      (coeff_frobeniusDiffPoly_mem_primeField (K := K) M r) hcomp.symm).trans hcomp.symm⟩

private lemma frobeniusDiffPoly_dvd_of_polyIterate_dvd {K : Type*} [Field K] [Finite K]
    {A A_star R : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A)
    (hR : IsAdditivePoly K R) (hA_star_eq : A_star = R ^ Nat.card K) {r k : ℕ}
    (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r)
    (hdvd : A.polyIterate (plateauMax K A 0) ∣ A_star.polyIterate k) :
    frobeniusDiffPoly K (splittingDegIter K A 1) 0 ∣ A_star.polyIterate (k + 1) := by
  set s₀ := plateauMax K A 0; set M := splittingDegIter K A 1
  have hAs₀_ne :=
    polyIterate_ne_zero_of_natDegree_pos (one_le_natDegree_of_not_exceptionalAdditive hA hne) s₀
  have hA_star : IsAdditivePoly K A_star := hA_star_eq ▸ hR.pow_natCard
  obtain ⟨E, hE, hEeq⟩ :=
    (additive_dvd_iff_exists_comp (hA.polyIterate s₀) hAs₀_ne (hA_star.polyIterate k)).mp hdvd
  have hcomp1 : A_star.polyIterate (k + 1) = E.comp (frobeniusDiffPoly K M r) := by
    rw [polyIterate_succ_right, hEeq, comp_assoc, (comm_of_companion hA hne hcomp).2, hcomp]
  have hdvd_r : frobeniusDiffPoly K M r ∣ A_star.polyIterate (k + 1) := by
    obtain ⟨Q, hQ⟩ : X ∣ E := X_dvd_iff.mpr hE.coeff_zero_eq_zero
    exact ⟨Q.comp (frobeniusDiffPoly K M r),
      by rw [hcomp1]; nth_rw 1 [hQ]; rw [mul_comp, X_comp, mul_comm]⟩
  have hdvd0 : frobeniusDiffPoly K M 0 ∣ frobeniusDiffPoly K M r := by
    nth_rw 2 [frobeniusDiffPoly_eq_pow]
    exact dvd_pow_self (frobeniusDiffPoly K M 0) (pow_ne_zero r (Finite.card_pos (α := K)).ne')
  exact dvd_trans hdvd0 hdvd_r

private lemma polyIterate_dvd_of_dvd_polyIterate {K : Type*} [Field K] [Finite K]
    {A A_star R : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A)
    (hR : IsAdditivePoly K R) (hA_star_eq : A_star = R ^ Nat.card K) {r l : ℕ}
    (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r)
    (hdvd : A ∣ A_star.polyIterate l) {n : ℕ} :
    A.polyIterate n ∣ A_star.polyIterate (l * n) := by
  have hAdeg := one_le_natDegree_of_not_exceptionalAdditive hA hne
  have hA_star : IsAdditivePoly K A_star := hA_star_eq ▸ hR.pow_natCard
  obtain ⟨E, hE, hEeq⟩ := (additive_dvd_iff_exists_comp hA
    (ne_zero_of_not_exceptionalAdditive hne) (hA_star.polyIterate l)).mp hdvd
  have hcomm := (comm_of_companion hA hne hcomp).1
  have hAE : A.comp E = E.comp A := by
    apply comp_right_cancel hAdeg
    rw [comp_assoc, ← hEeq, ← comp_comm_polyIterate_left hcomm.symm l, hEeq, comp_assoc]
  have hit : A_star.polyIterate (l * n) = (E.polyIterate n).comp (A.polyIterate n) := by
    rw [polyIterate_mul, hEeq, polyIterate_comp_of_comm hAE.symm n]
  obtain ⟨Q, hQ⟩ : X ∣ E.polyIterate n := X_dvd_iff.mpr (hE.polyIterate n).coeff_zero_eq_zero
  exact ⟨Q.comp (A.polyIterate n), by rw [hit]; nth_rw 1 [hQ]; rw [mul_comp, X_comp, mul_comm]⟩

private lemma companion_comp_iterate_eq_frobeniusDiffPoly {K : Type*} [Field K] [Finite K]
    {A A_star : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A)
    {r : ℕ} (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r) (i : ℕ) :
    (A_star.polyIterate (ringChar K ^ i)).comp
        (A.polyIterate (plateauMax K A 0 * ringChar K ^ i)) =
      frobeniusDiffPoly K (splittingDegIter K A 1 * ringChar K ^ i) (r * ringChar K ^ i) := by
  have hcomm_s₀ := (comm_of_companion hA hne hcomp).2
  rw [polyIterate_mul, ← polyIterate_comp_of_comm hcomm_s₀.symm, hcomp,
    polyIterate_frobeniusDiffPoly_pow_char]

private lemma plateauMax_ge_mul_char_pow {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (i : ℕ) :
    plateauMax K A 0 * ringChar K ^ i ≤ plateauMax K A i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (plateauMax K A 0 * ringChar K ^ i)]
    exact (Nat.mul_le_mul_left _ ih).trans (plateauMax_succ_ge_char_mul hA hne i)

private lemma dvd_polyIterate_add_of_frobeniusDiffPoly_dvd {K : Type*} [Field K] [Finite K]
    {A A_star R : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A)
    (hR : IsAdditivePoly K R) (hA_star_eq : A_star = R ^ Nat.card K) {r n : ℕ}
    (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r)
    (hdvd : frobeniusDiffPoly K (splittingDegIter K A 1) 0 ∣ A_star.polyIterate n) :
    A ∣ A_star.polyIterate (n + r) := by
  have hA_star : IsAdditivePoly K A_star := hA_star_eq ▸ hR.pow_natCard
  have hdvd_frob : frobeniusDiffPoly K (splittingDegIter K A 1) r ∣
      A_star.polyIterate (n + r) := by
    rw [frobeniusDiffPoly_eq_pow]
    exact dvd_trans (pow_dvd_pow_of_dvd hdvd _)
      (pow_natCard_pow_dvd_polyIterate_add hR hA_star_eq n r)
  obtain ⟨Q, hQ⟩ : X ∣ A_star := X_dvd_iff.mpr hA_star.coeff_zero_eq_zero
  exact dvd_trans (polyIterate_one A ▸
    polyIterate_dvd_of_eval_zero hA.eval_zero (plateauMax_pos hA hne 0))
    (dvd_trans (hcomp ▸ ⟨Q.comp (A.polyIterate (plateauMax K A 0)),
      by nth_rw 1 [hQ]; rw [mul_comp, X_comp, mul_comm]⟩) hdvd_frob)

private lemma isNilpotent_companion_iff_exists_plateauMax_gt {K : Type*} [Field K] [Finite K]
    {A A_star R : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A)
    (hR : IsAdditivePoly K R) (hA_star_eq : A_star = R ^ Nat.card K) {r : ℕ}
    (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r) :
    IsNilpotent (additiveEvalAddEnd K (hA_star_eq ▸ hR.pow_natCard) (splittingDegIter K A 1)) ↔
      ∃ i : ℕ, plateauMax K A 0 * ringChar K ^ i < plateauMax K A i := by
  set p := ringChar K; set q := Nat.card K; set s₀ := plateauMax K A 0
  set M := splittingDegIter K A 1
  have hp := CharP.prime_ringChar K; have hM_pos : 1 ≤ M := splittingDeg_pos K (A.polyIterate 1)
  have hA0 := ne_zero_of_not_exceptionalAdditive hne
  have hAdeg := one_le_natDegree_of_not_exceptionalAdditive hA hne
  have hA_star : IsAdditivePoly K A_star := hA_star_eq ▸ hR.pow_natCard
  rw [isNilpotent_additiveEvalAddEnd_iff_dvd hA_star hM_pos]
  constructor
  · rintro ⟨n, _, hdvd_n⟩
    have hdvd_A_pi : A ∣ A_star.polyIterate (p ^ (n + r)) :=
      dvd_trans (dvd_polyIterate_add_of_frobeniusDiffPoly_dvd hA hne hR hA_star_eq hcomp hdvd_n)
        (polyIterate_dvd_of_eval_zero hA_star.eval_zero (Nat.lt_pow_self hp.one_lt).le)
    obtain ⟨E, hE, hEeq⟩ :=
      (additive_dvd_iff_exists_comp hA hA0 (hA_star.polyIterate (p ^ (n + r)))).mp hdvd_A_pi
    have hEcomp : E.comp (A.polyIterate (s₀ * p ^ (n + r) + 1)) =
        frobeniusDiffPoly K (M * p ^ (n + r)) (r * p ^ (n + r)) := by
      rw [polyIterate_succ, ← comp_assoc, ← hEeq,
        companion_comp_iterate_eq_frobeniusDiffPoly hA hne hcomp (n + r)]
    have hMp_pos : 1 ≤ M * p ^ (n + r) := Nat.mul_pos hM_pos (pow_pos hp.pos _)
    have hwit : ∃ (r' : ℕ) (B' : K[X]), IsAdditivePoly K B' ∧
        B'.comp (A.polyIterate (s₀ * p ^ (n + r) + 1)) =
          frobeniusDiffPoly K (M * p ^ (n + r)) r' := ⟨r * p ^ (n + r), E, hE, hEcomp⟩
    have hsp := ((splits_extField_tfae_frobeniusDiffPoly (hA.polyIterate (s₀ * p ^ (n + r) + 1))
      (polyIterate_ne_zero_of_natDegree_pos hAdeg _) hMp_pos).out 3 1).mp hwit
    have hdvd_deg := (splittingDeg_dvd_iff hMp_pos).mpr hsp
    refine ⟨n + r, by_contra fun hnot ↦ ?_⟩
    have heq_s : plateauMax K A (n + r) = s₀ * p ^ (n + r) :=
      le_antisymm (not_lt.mp hnot) (plateauMax_ge_mul_char_pow hA hne (n + r))
    have hhi : s₀ * p ^ (n + r) + 1 ≤ plateauMax K A (n + r + 1) := by
      rw [← heq_s]
      exact (by nlinarith [hp.two_le, plateauMax_pos hA hne (n + r)] :
        plateauMax K A (n + r) + 1 ≤ p * plateauMax K A (n + r)).trans
          (plateauMax_succ_ge_char_mul hA hne (n + r))
    have hdeg_eq :=
      splittingDegIter_eq_of_lt_le_plateauMax hA hne (heq_s ▸ Nat.lt_succ_self _) hhi
    rw [← splittingDegIter_def, hdeg_eq] at hdvd_deg
    exact absurd (Nat.le_of_dvd hMp_pos hdvd_deg) (not_le_of_gt
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)) hM_pos))
  · rintro ⟨i, hi_lt⟩
    obtain ⟨h, _, _, hsep⟩ := exists_separable_additive_polyIterate hA hne
    set k := s₀ * p ^ i + 1; obtain ⟨A_k, hA_k, hA_k_sep, _, hAk_eq⟩ := hsep k
    have hMp_pos : 1 ≤ M * p ^ i := Nat.mul_pos hM_pos (pow_pos hp.pos i)
    have hAk_splits : (A_k.map (algebraMap K (extField K (M * p ^ i)))).Splits := by
      have hdvd_s : splittingDegIter K A k ∣ M * p ^ i := by
        rw [← splittingDegIter_plateauMax hA hne i]
        exact splittingDegIter_dvd_of_le hA.eval_zero (Nat.succ_pos _) hi_lt
      exact ((splittingDeg_dvd_iff hMp_pos).mp hdvd_s).of_dvd
        (map_ne_zero (polyIterate_ne_zero_of_natDegree_pos hAdeg k))
        (Polynomial.map_dvd _ (hAk_eq ▸ dvd_pow_self A_k (pow_ne_zero _ hp.ne_zero)))
    have hAk_dvd := separable_additive_dvd_frobeniusDiffPoly_zero hA_k hA_k_sep hMp_pos hAk_splits
    set m := h * k
    have hp_le_q : p ≤ q := by
      let _ := Fintype.ofFinite K; obtain ⟨e, _, hcard⟩ := FiniteField.card K p
      rw [← Nat.card_eq_fintype_card] at hcard; dsimp only [q]; rw [hcard]
      exact Nat.le_self_pow e.pos.ne' p
    have hpow_le : p ^ m ≤ q ^ (r * p ^ i + m) := (Nat.pow_le_pow_left hp_le_q m).trans
      (Nat.pow_le_pow_right Finite.card_pos (Nat.le_add_left m _))
    have hdvd_comp : A.polyIterate k ∣
        (A_star.polyIterate (p ^ i + m)).comp (A.polyIterate (s₀ * p ^ i)) := by
      have hdvd1 := dvd_trans (hAk_eq ▸ pow_dvd_pow A_k hpow_le) (pow_dvd_pow_of_dvd hAk_dvd _)
      rw [pow_add, pow_mul, ← frobeniusDiffPoly_eq_pow,
        ← companion_comp_iterate_eq_frobeniusDiffPoly hA hne hcomp i, ← pow_comp] at hdvd1
      obtain ⟨Q, hQ⟩ := pow_natCard_pow_dvd_polyIterate_add hR hA_star_eq (p ^ i) m
      exact dvd_trans hdvd1 ⟨Q.comp (A.polyIterate (s₀ * p ^ i)), by rw [hQ, mul_comp, mul_comm]⟩
    obtain ⟨E, hE, hEeq⟩ := (additive_dvd_iff_exists_comp (hA.polyIterate k)
      (polyIterate_ne_zero_of_natDegree_pos hAdeg k)
      ((hA_star.polyIterate (p ^ i + m)).comp (hA.polyIterate (s₀ * p ^ i)))).mp hdvd_comp
    have hA_star_eq_EA : A_star.polyIterate (p ^ i + m) = E.comp A := by
      refine comp_right_cancel (A := A.polyIterate (s₀ * p ^ i))
        (by rw [natDegree_polyIterate]; exact Nat.one_le_pow _ _ hAdeg) ?_
      rw [hEeq, comp_assoc, show k = s₀ * p ^ i + 1 from rfl, polyIterate_succ]
    obtain ⟨Q, hQ⟩ : X ∣ E := X_dvd_iff.mpr hE.coeff_zero_eq_zero
    exact ⟨(p ^ i + m) * s₀ + 1, Nat.le_add_left 1 _,
      frobeniusDiffPoly_dvd_of_polyIterate_dvd hA hne hR hA_star_eq hcomp
        (polyIterate_dvd_of_dvd_polyIterate hA hne hR hA_star_eq hcomp ⟨Q.comp A,
          by rw [hA_star_eq_EA]; nth_rw 1 [hQ]; rw [mul_comp, X_comp, mul_comm]⟩)⟩

private lemma limitConstant_eq_iff_forall_plateauMax_eq {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) :
    limitConstant K A = (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 ↔
      ∀ i : ℕ, plateauMax K A i = plateauMax K A 0 * ringChar K ^ i := by
  have hp := CharP.prime_ringChar K
  have hM_pos : (0 : ℝ) < splittingDegIter K A 1 :=
    Nat.cast_pos.mpr (splittingDeg_pos K (A.polyIterate 1))
  have hs₀_pos : (0 : ℝ) < plateauMax K A 0 := Nat.cast_pos.mpr (plateauMax_pos hA hne 0)
  constructor
  · intro hlim i
    have hs0_eq : splittingRatio K A (plateauMax K A 0) =
        (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 := by
      rw [splittingRatio_def, splittingDegIter_plateauMax hA hne 0, pow_zero, mul_one]
    have hrat_eq : splittingRatio K A (plateauMax K A i) =
        (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 :=
      le_antisymm ((splittingRatio_plateauMax_antitone hA hne (Nat.zero_le i)).trans_eq hs0_eq)
        (hlim ▸ limitConstant_le_splittingRatio_plateauMax K A i)
    rw [splittingRatio_def, splittingDegIter_plateauMax hA hne i] at hrat_eq
    have hsi_pos : (0 : ℝ) < plateauMax K A i := Nat.cast_pos.mpr (plateauMax_pos hA hne i)
    have hmul := (div_eq_div_iff hsi_pos.ne' hs₀_pos.ne').mp hrat_eq
    push_cast at hmul
    exact Nat.cast_injective (mul_left_cancel₀ hM_pos.ne' (by
      push_cast; linarith [show (splittingDegIter K A 1 : ℝ) * (ringChar K : ℝ) ^ i *
        (plateauMax K A 0 : ℝ) = (splittingDegIter K A 1 : ℝ) *
          ((plateauMax K A 0 : ℝ) * (ringChar K : ℝ) ^ i) by ring]))
  · intro hs_eq
    have hconst : (fun i ↦ splittingRatio K A (plateauMax K A i)) =
        fun _ ↦ (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 := by
      ext i; rw [splittingRatio_def, splittingDegIter_plateauMax hA hne i, hs_eq i]
      have hp_ne : ((ringChar K : ℝ) ^ i) ≠ 0 := pow_ne_zero i (Nat.cast_ne_zero.mpr hp.ne_zero)
      push_cast; field_simp [hp_ne, hs₀_pos.ne']
    have ht := tendsto_splittingRatio_plateauMax hA hne
    rw [hconst] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds

/-- For non-exceptional additive $A \in K[X]$ and any companion polynomial $A_* = R^{|K|}$
satisfying $A_* \circ A^{(s_0)} = \mathcal{S}_{M, r}$ ($r \ge 0$), we have $c_A \le M / s_0$, with
equality iff $x \mapsto A_*(x)$ is not nilpotent on `extField K M`; in the equality case,
$s_A(n) = M \cdot p^{\lceil \log_p(n / s_0) \rceil}$ for all $n > s_0$. -/
theorem companionPoly_limitConstant_le_and_eq_iff {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A)
    (A_star R : K[X]) (r : ℕ) (hR : IsAdditivePoly K R)
    (hA_star_eq : A_star = R ^ Nat.card K)
    (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r) :
    limitConstant K A ≤ (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 ∧
      (limitConstant K A = (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 ↔
        ¬ IsNilpotent
          (additiveEvalAddEnd K (hA_star_eq ▸ hR.pow_natCard) (splittingDegIter K A 1))) ∧
      (limitConstant K A = (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 →
        ∀ n : ℕ, plateauMax K A 0 < n →
          splittingDegIter K A n =
            splittingDegIter K A 1 *
              ringChar K ^ Nat.ceil (Real.logb (ringChar K) ((n : ℝ) / plateauMax K A 0))) := by
  refine ⟨limitConstant_le_div_plateauMax_zero hA hne, ?_, ?_⟩
  · rw [limitConstant_eq_iff_forall_plateauMax_eq hA hne,
      isNilpotent_companion_iff_exists_plateauMax_gt hA hne hR hA_star_eq hcomp]
    push Not
    exact forall_congr' fun i ↦
      ⟨fun heq ↦ heq.le, fun hle ↦ le_antisymm hle (plateauMax_ge_mul_char_pow hA hne i)⟩
  · intro hlim n hn
    have hs_eq := (limitConstant_eq_iff_forall_plateauMax_eq hA hne).mp hlim
    set p := ringChar K; set s₀ := plateauMax K A 0
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (CharP.prime_ringChar K).one_lt
    have hs₀_pos : (0 : ℝ) < s₀ := Nat.cast_pos.mpr (plateauMax_pos hA hne 0)
    have hdiv_gt : (1 : ℝ) < (n : ℝ) / s₀ := (one_lt_div hs₀_pos).mpr (by exact_mod_cast hn)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (Nat.ceil_pos.mpr (Real.logb_pos hp1 hdiv_gt))
    have hrpow_lt := (Real.lt_logb_iff_rpow_lt hp1 (zero_lt_one.trans hdiv_gt)).mp
      (Nat.lt_ceil.mp (by rw [hj]; exact Nat.lt_succ_self j))
    have hrpow_le := (Real.logb_le_iff_le_rpow hp1 (zero_lt_one.trans hdiv_gt)).mp
      (Nat.le_ceil (Real.logb p ((n : ℝ) / s₀)))
    rw [Real.rpow_natCast] at hrpow_lt; rw [hj, Real.rpow_natCast] at hrpow_le
    have hlo : plateauMax K A j < n := Nat.cast_lt (α := ℝ).mp (by
      have h := (lt_div_iff₀ hs₀_pos).mp hrpow_lt; rw [hs_eq j]; push_cast; rwa [mul_comm])
    have hhi : n ≤ plateauMax K A (j + 1) := Nat.cast_le (α := ℝ).mp (by
      have h := (div_le_iff₀ hs₀_pos).mp hrpow_le; rw [hs_eq (j + 1)]; push_cast; rwa [mul_comm])
    rw [hj]; exact splittingDegIter_eq_of_lt_le_plateauMax hA hne hlo hhi

/-- Version of `companionPoly_limitConstant_le_and_eq_iff` expressed via the `ZMod (ringChar K)`-
linear endomorphism `(additiveEvalAddEnd ...).toZModLinearMap (ringChar K)`. -/
theorem companionPoly_limitConstant_le_and_eq_iff_zmod {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A)
    [Module (ZMod (ringChar K)) (extField K (splittingDegIter K A 1))]
    (A_star R : K[X]) (r : ℕ) (hR : IsAdditivePoly K R)
    (hA_star_eq : A_star = R ^ Nat.card K)
    (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r) :
    limitConstant K A ≤ (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 ∧
      (limitConstant K A = (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 ↔
        ¬ IsNilpotent
          ((additiveEvalAddEnd K (hA_star_eq ▸ hR.pow_natCard)
            (splittingDegIter K A 1)).toZModLinearMap (ringChar K))) ∧
      (limitConstant K A = (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 →
        ∀ n : ℕ, plateauMax K A 0 < n →
          splittingDegIter K A n =
            splittingDegIter K A 1 *
              ringChar K ^ Nat.ceil (Real.logb (ringChar K) ((n : ℝ) / plateauMax K A 0))) := by
  have hmain := companionPoly_limitConstant_le_and_eq_iff hA hne A_star R r hR hA_star_eq hcomp
  exact ⟨hmain.1,
    hmain.2.1.trans (not_congr (isNilpotent_additiveEvalAddEnd_iff_toZModLinearMap _ _).symm),
    hmain.2.2⟩

/-- Bundled statement of the main theorem for a non-exceptional additive polynomial $A \in K[X]$
over a finite field $K$: the multiplicative $p$-step and affine shift properties, cluster point
intervals for $A$ and $A + C\,b$, iterate scaling, existence of the companion polynomial $A_*$,
and the nilpotence criterion for $c_A = M / s_0$ together with the closed formula for $s_A(n)$. -/
theorem theorem_main {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) :
    (∀ n : ℕ, 1 ≤ n →
      (splittingDegIter K A (n * ringChar K) = splittingDegIter K A n ∨
        splittingDegIter K A (n * ringChar K) = ringChar K * splittingDegIter K A n) ∧
      ∃ i : ℕ, (i : ℝ) < Real.logb (ringChar K) n + 1 ∧
        splittingDegIter K A n = splittingDegIter K A 1 * ringChar K ^ i) ∧
    (∀ (b : K) (n : ℕ), 1 ≤ n →
      splittingDegIter K (A + C b) n = splittingDegIter K A n ∨
        splittingDegIter K (A + C b) n = ringChar K * splittingDegIter K A n) ∧
    (BddAbove (Set.range (splittingRatio K A)) ∧ 0 < limitConstant K A ∧
      {L : ℝ | MapClusterPt L Filter.atTop (splittingRatio K A)} =
        Set.Icc (limitConstant K A) ((ringChar K : ℝ) * limitConstant K A)) ∧
    (∀ b : K, BddAbove (Set.range (splittingRatio K (A + C b))) ∧
      {L : ℝ | MapClusterPt L Filter.atTop (splittingRatio K (A + C b))} ⊆
        Set.Icc (limitConstant K A) ((ringChar K : ℝ) ^ 2 * limitConstant K A)) ∧
    (∀ k : ℕ, 1 ≤ k → limitConstant K (A.polyIterate k) = (k : ℝ) * limitConstant K A) ∧
    (∃ A_star R : K[X], ∃ r : ℕ,
      1 ≤ r ∧ ∃ hR : IsAdditivePoly K R, A_star = R ^ Nat.card K ∧
        A_star.comp (A.polyIterate (plateauMax K A 0)) =
          frobeniusDiffPoly K (splittingDegIter K A 1) r ∧
        limitConstant K A ≤ (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 ∧
        (limitConstant K A = (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 ↔
          ¬ IsNilpotent
            (additiveEvalAddEnd K (IsAdditivePoly.pow_natCard hR) (splittingDegIter K A 1))) ∧
        (limitConstant K A = (splittingDegIter K A 1 : ℝ) / plateauMax K A 0 →
          ∀ n : ℕ, plateauMax K A 0 < n →
            splittingDegIter K A n =
              splittingDegIter K A 1 *
                ringChar K ^ Nat.ceil (Real.logb (ringChar K) ((n : ℝ) / plateauMax K A 0)))) := by
  have hA0 := ne_zero_of_not_exceptionalAdditive hne
  refine ⟨fun n hn ↦ ⟨splittingDegIter_mul_char hA hA0 hn,
      exists_splittingDegIter_eq_mul_char_pow hA hA0 hn⟩,
    fun b _ hn ↦ splittingDegIter_add_C_mem hA hA0 b hn,
    ⟨bddAbove_splittingRatio_additive hA hA0, limitConstant_pos hA hne,
      clusterPts_splittingRatio_eq_Icc hA hne⟩,
    fun b ↦ ⟨bddAbove_splittingRatio_affine hA hA0 b,
      clusterPts_splittingRatio_affine_subset_Icc hA hne b⟩,
    fun k hk ↦ limitConstant_polyIterate hA hne hk, ?_⟩
  obtain ⟨A_star, R, r, hr, hR, hA_star_eq, hcomp⟩ := exists_companionPoly hA hne
  subst hA_star_eq
  exact ⟨R ^ Nat.card K, R, r, hr, hR, rfl, hcomp,
    companionPoly_limitConstant_le_and_eq_iff hA hne _ R r hR rfl hcomp⟩

/-! ### 3. Periodic Points and Reversed Orbits -/

private lemma periodicPts_eq_singleton_zero_aux {K : Type*} [Field K] [Finite K]
    {N : K[X]} (hN : IsAdditivePoly K N) (M : ℕ)
    [Module (ZMod (ringChar K)) (extField K M)]
    (hNil : IsNilpotent (additiveEvalAddEnd K hN M)) :
    Function.periodicPts (additiveEvalAddEnd K hN M) = {0} := by
  let T : Module.End (ZMod (ringChar K)) (extField K M) :=
    (additiveEvalAddEnd K hN M).toZModLinearMap (ringChar K)
  have hT : IsNilpotent T := (isNilpotent_additiveEvalAddEnd_iff_toZModLinearMap hN M).mpr hNil
  change Function.periodicPts T = {0}
  rw [← periodicSubmodule_def T, periodicSubmodule_eq_bot_of_isNilpotent hT, Submodule.bot_coe]

/-- If $N \in K[X]$ is additive and `additiveEvalAddEnd K hN M` is nilpotent, then `0` is its
only periodic point in `extField K M`. -/
theorem periodicPts_eq_singleton_zero_of_isNilpotent {K : Type*} [Field K] [Finite K]
    {N : K[X]} (hN : IsAdditivePoly K N) (M : ℕ)
    (hNil : IsNilpotent (additiveEvalAddEnd K hN M)) :
    Function.periodicPts (additiveEvalAddEnd K hN M) = {0} :=
  @periodicPts_eq_singleton_zero_aux K _ _ N hN M
    (AddCommGroup.zmodModule (ringChar_nsmul_extField K M)) hNil

/-- The reversed orbit $F^{-\infty}(0) = \bigcup_{j \ge 0} \{y \in \overline{K} : F^{(j)}(y) = 0\}$
of $0$ under $F \in K[X]$ in `AlgebraicClosure K`. -/
def reversedOrbit (K : Type*) [Field K] (F : K[X]) : Set (AlgebraicClosure K) :=
  ⋃ j : ℕ, {y : AlgebraicClosure K | aeval y (F.polyIterate j) = 0}

/-- Definitional unfolding of `reversedOrbit`. -/
theorem reversedOrbit_def (K : Type*) [Field K] (F : K[X]) :
    reversedOrbit K F = ⋃ j : ℕ, {y : AlgebraicClosure K | aeval y (F.polyIterate j) = 0} := rfl

/-- Membership characterization for `reversedOrbit`. -/
@[simp, grind =]
theorem mem_reversedOrbit {K : Type*} [Field K] {F : K[X]}
    {y : AlgebraicClosure K} :
    y ∈ reversedOrbit K F ↔ ∃ j : ℕ, aeval y (F.polyIterate j) = 0 := by
  simp [reversedOrbit_def]

/-- For any companion polynomial $A_* = R^{|K|}$ satisfying
$A_* \circ A^{(s_0)} = \mathcal{S}_{M, r}$, `additiveEvalAddEnd K hA_star M` is nilpotent iff for
every $n \ge 1$ there exists $k \ge 1$ with $A^{(n)} \mid A_*^{(k)}$. -/
theorem isNilpotent_iff_forall_dvd_iterate {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A)
    (A_star R : K[X]) (r : ℕ) (hr : 1 ≤ r) (hR : IsAdditivePoly K R)
    (hA_star_eq : A_star = R ^ Nat.card K)
    (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r) :
    IsNilpotent
        (additiveEvalAddEnd K (hA_star_eq ▸ hR.pow_natCard) (splittingDegIter K A 1)) ↔
      ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ A.polyIterate n ∣ A_star.polyIterate k := by
  rw [isNilpotent_additiveEvalAddEnd_iff_dvd (hA_star_eq ▸ hR.pow_natCard)
    (splittingDeg_pos K (A.polyIterate 1))]
  constructor
  · rintro ⟨n₀, _, hdvd_n₀⟩ n hn
    exact ⟨(n₀ + r) * n, Nat.mul_pos (Nat.le_add_left_of_le hr) hn,
      polyIterate_dvd_of_dvd_polyIterate hA hne hR hA_star_eq hcomp
        (dvd_polyIterate_add_of_frobeniusDiffPoly_dvd hA hne hR hA_star_eq hcomp hdvd_n₀)⟩
  · intro hall
    obtain ⟨k, _, hdvd_s₀⟩ := hall (plateauMax K A 0) (plateauMax_pos hA hne 0)
    exact ⟨k + 1, Nat.le_add_left 1 k,
      frobeniusDiffPoly_dvd_of_polyIterate_dvd hA hne hR hA_star_eq hcomp hdvd_s₀⟩

/-- Under nilpotence of `additiveEvalAddEnd K hA_star M`, the reversed orbit of $0$ under $A$ is
contained in the reversed orbit of $0$ under $A_*$. -/
theorem reversedOrbit_subset_of_isNilpotent {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A)
    (A_star R : K[X]) (r : ℕ) (hr : 1 ≤ r) (hR : IsAdditivePoly K R)
    (hA_star_eq : A_star = R ^ Nat.card K)
    (hcomp : A_star.comp (A.polyIterate (plateauMax K A 0)) =
      frobeniusDiffPoly K (splittingDegIter K A 1) r)
    (hNil : IsNilpotent
      (additiveEvalAddEnd K (hA_star_eq ▸ hR.pow_natCard) (splittingDegIter K A 1))) :
    reversedOrbit K A ⊆ reversedOrbit K A_star := by
  intro y hy
  obtain ⟨j, hj⟩ := mem_reversedOrbit.mp hy
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact mem_reversedOrbit.mpr ⟨0, by simpa [polyIterate_zero] using hj⟩
  · obtain ⟨k, _, Q, hQ⟩ :=
      (isNilpotent_iff_forall_dvd_iterate hA hne A_star R r hr hR hA_star_eq hcomp).mp hNil j hj_pos
    exact mem_reversedOrbit.mpr ⟨k, by rw [hQ, map_mul, hj, zero_mul]⟩

/-! ### 4. Step-Function Growth and Short-Step Stability -/

section CommentsOnMain

open Filter
open scoped Topology

/-- Preimage of $(0, \alpha p^j]$ under $n \mapsto \alpha p^{\lceil \log_p(\beta n) \rceil}$
equals `Set.Icc 1 (Nat.floor ((p : ℝ) ^ j / β))`. -/
theorem stepFunction_preimage_eq_Icc {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p : ℕ} (hp : 1 < p)
    (j : ℕ) :
    {n : ℕ | 1 ≤ n ∧ α * (p : ℝ) ^ Int.ceil (Real.logb p (β * n)) ≤ α * (p : ℝ) ^ j} =
      Set.Icc 1 (Nat.floor ((p : ℝ) ^ j / β)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  ext n; simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_congr_right_iff]; intro hn
  rw [mul_le_mul_iff_right₀ hα]
  nth_rw 1 [← zpow_natCast (p : ℝ) j]
  rw [zpow_le_zpow_iff_right₀ hp1, Int.ceil_le, Int.cast_natCast,
    Real.logb_le_iff_le_rpow hp1 (mul_pos hβ (Nat.cast_pos.mpr hn)), Real.rpow_natCast,
    mul_comm β (n : ℝ), ← le_div_iff₀ hβ, Nat.le_floor_iff (by positivity)]

/-- Preimage set, cardinality, and $1 / p$ ratio limit for the step function
$n \mapsto \alpha p^{\lceil \log_p(\beta n) \rceil}$. -/
theorem stepFunction_preimage_card {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p : ℕ} (hp : 1 < p) :
    (∀ j : ℕ,
      {n : ℕ | 1 ≤ n ∧ α * (p : ℝ) ^ Int.ceil (Real.logb p (β * n)) ≤ α * (p : ℝ) ^ j} =
        Set.Icc 1 (Nat.floor ((p : ℝ) ^ j / β)) ∧
      ({n : ℕ | 1 ≤ n ∧ α * (p : ℝ) ^ Int.ceil (Real.logb p (β * n)) ≤ α * (p : ℝ) ^ j}).ncard =
        Nat.floor ((p : ℝ) ^ j / β)) ∧
    Tendsto
      (fun j : ℕ ↦ (Nat.floor ((p : ℝ) ^ j / β) : ℝ) / Nat.floor ((p : ℝ) ^ (j + 1) / β))
      atTop (nhds (1 / (p : ℝ))) := by
  refine ⟨fun j ↦ ⟨stepFunction_preimage_eq_Icc hα hβ hp j, ?_⟩, ?_⟩
  · rw [stepFunction_preimage_eq_Icc hα hβ hp j, ← Finset.coe_Icc, Set.ncard_coe_finset,
      Nat.card_Icc]; simp
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
    have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
    let x : ℕ → ℝ := fun j ↦ (p : ℝ) ^ j / β
    have hx_pos : ∀ j, 0 < x j := fun j ↦ by positivity
    have hx_top : Tendsto x atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hp1).atTop_mul_const (inv_pos.mpr hβ)
    have hinv : Tendsto (fun j ↦ 1 - 1 / x j) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hx_top)
    have hfl_div : Tendsto (fun j ↦ (Nat.floor (x j) : ℝ) / x j) atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinv tendsto_const_nhds (fun j ↦ ?_)
        (fun j ↦ (div_le_one (hx_pos j)).mpr (Nat.floor_le (hx_pos j).le))
      have hsub : x j - 1 ≤ Nat.floor (x j) := by linarith [Nat.lt_floor_add_one (x j)]
      exact (div_le_div_of_nonneg_right hsub (hx_pos j).le).trans_eq'
        (by rw [sub_div, div_self (hx_pos j).ne'])
    have hfl_succ : Tendsto (fun j ↦ x (j + 1) / (Nat.floor (x (j + 1)) : ℝ)) atTop (nhds 1) := by
      simpa only [inv_one, Function.comp_apply, inv_div] using
        ((hfl_div.comp (tendsto_add_atTop_nat 1)).inv₀ one_ne_zero)
    have hlim := (hfl_div.mul (tendsto_const_nhds (x := 1 / (p : ℝ)))).mul hfl_succ
    rw [one_mul, mul_one] at hlim
    refine hlim.congr fun j ↦ ?_
    have hxj : x (j + 1) = (p : ℝ) * x j := by simp only [x, pow_succ', mul_div_assoc]
    by_cases hfl0 : (Nat.floor (x (j + 1)) : ℝ) = 0
    · simp only [x] at hfl0 ⊢; simp [hfl0]
    · dsimp only [x] at hxj hfl0 ⊢; rw [hxj]; field_simp [hp0, (hx_pos j).ne', hfl0]

/-- For non-exceptional additive $A \in K[X]$, the set of $n \ge 1$ with
$s_A(n) \le s_A(1) \cdot \mathrm{ringChar}(K)^j$ equals `Set.Icc 1 (plateauMax K A j)`, and has
cardinality `plateauMax K A j`. -/
theorem splittingDegIter_preimage_eq_Icc {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (j : ℕ) :
    {n : ℕ | 1 ≤ n ∧ splittingDegIter K A n ≤ splittingDegIter K A 1 * ringChar K ^ j} =
      Set.Icc 1 (plateauMax K A j) ∧
    ({n : ℕ | 1 ≤ n ∧ splittingDegIter K A n ≤ splittingDegIter K A 1 * ringChar K ^ j}).ncard =
      plateauMax K A j := by
  have heq : {n : ℕ | 1 ≤ n ∧ splittingDegIter K A n ≤ splittingDegIter K A 1 * ringChar K ^ j} =
      Set.Icc 1 (plateauMax K A j) := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_congr_right_iff]; intro hn
    refine ⟨fun hle ↦ by_contra fun hgt ↦ ?_, fun hle ↦ ?_⟩
    · have hlt : plateauMax K A j < n := not_le.mp hgt
      have hval := splittingDegIter_eq_of_lt_le_plateauMax hA hne (Nat.lt_succ_self _)
        (plateauMax_strictMono hA hne (Nat.lt_succ_self j))
      have hdvd := splittingDegIter_dvd_of_le hA.eval_zero (Nat.succ_pos _) hlt
      rw [hval] at hdvd
      have hle1 := Nat.le_of_dvd (splittingDeg_pos K (A.polyIterate n)) hdvd
      have hlt_pow := Nat.pow_lt_pow_right (CharP.prime_ringChar K).one_lt (Nat.lt_succ_self j)
      exact absurd (hle1.trans hle) (not_le_of_gt
        (Nat.mul_lt_mul_of_pos_left hlt_pow (splittingDeg_pos K (A.polyIterate 1))))
    · have hdvd := splittingDegIter_dvd_of_le hA.eval_zero hn hle
      rw [splittingDegIter_plateauMax hA hne j] at hdvd
      exact Nat.le_of_dvd (Nat.mul_pos (splittingDeg_pos K (A.polyIterate 1))
        (pow_pos (CharP.prime_ringChar K).pos j)) hdvd
  refine ⟨heq, ?_⟩
  rw [heq, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; simp

/-- For non-exceptional additive $A \in K[X]$,
$\limsup_{j \to \infty} s_j / s_{j+1} \le 1 / \mathrm{ringChar}(K)$. -/
theorem limsup_plateauMax_div_succ_le {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) :
    limsup (fun j ↦ (plateauMax K A j : ℝ) / plateauMax K A (j + 1)) atTop ≤
      1 / (ringChar K : ℝ) := by
  have hp_pos : (0 : ℝ) < ringChar K := Nat.cast_pos.mpr (CharP.prime_ringChar K).pos
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun j ↦ (plateauMax K A j : ℝ) / plateauMax K A (j + 1)) := ⟨0, fun b hb ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_map.mp hb)
    exact (by positivity : (0 : ℝ) ≤ (plateauMax K A N : ℝ) / plateauMax K A (N + 1)).trans
      (hN N le_rfl)⟩
  refine limsup_le_of_le hcob (Eventually.of_forall fun j ↦ ?_)
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr (plateauMax_pos hA hne (j + 1))) hp_pos).mpr (by
    exact_mod_cast (mul_comm (ringChar K) (plateauMax K A j) ▸
      plateauMax_succ_ge_char_mul hA hne j).trans_eq (one_mul _).symm)

/-- For nonzero additive $A \in K[X]$, $n \ge 1$, and $r \le (\mathrm{ringChar}(K) - 1) \cdot n$,
$s_A(n + r) \in \{s_A(n), \mathrm{ringChar}(K) \cdot s_A(n)\}$. -/
theorem splittingDegIter_add_mem_of_le {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) {n r : ℕ} (hn : 1 ≤ n)
    (hr : r ≤ (ringChar K - 1) * n) :
    splittingDegIter K A (n + r) = splittingDegIter K A n ∨
      splittingDegIter K A (n + r) = ringChar K * splittingDegIter K A n := by
  have hp := CharP.prime_ringChar K
  have hle_np : n + r ≤ n * ringChar K := by nlinarith [Nat.sub_add_cancel hp.pos]
  have hdvd1 := splittingDegIter_dvd_of_le hA.eval_zero hn (Nat.le_add_right n r)
  have hdvd2 := splittingDegIter_dvd_of_le hA.eval_zero (hn.trans (Nat.le_add_right n r)) hle_np
  rcases splittingDegIter_mul_char hA hA0 hn with hsame | hmul
  · rw [hsame] at hdvd2; exact Or.inl (Nat.dvd_antisymm hdvd2 hdvd1)
  · rw [hmul] at hdvd2; obtain ⟨d, hd⟩ := hdvd1; rw [hd, mul_comm (ringChar K)] at hdvd2
    exact (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mul_dvd_mul_left
      (splittingDeg_pos K (A.polyIterate n)) hdvd2)).imp
      (fun h ↦ by rw [hd, h, mul_one]) (fun h ↦ by rw [hd, h, mul_comm])

end CommentsOnMain

end Papers.arxiv_2502_19141
