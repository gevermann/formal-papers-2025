/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P\'eter P. Varj\'u, Max Wenqiang Xu, "A
   random polynomial with multiplicative coefficients is almost surely irreducible",
   arXiv:2511.04240 (v2), https://arxiv.org/abs/2511.04240 (DOI:
   https://doi.org/10.1093/imrn/rnag178). Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.MahlerCompBound
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Polynomial Discriminants, Number Field Discriminants, and Modular Root Counting

Standard Lean axioms, `sorry`-free formalization of the algebraic core of Section 2 (`sc:PIT`,
`lm:A-B`) of P\'eter P. Varj\'u and Max Wenqiang Xu, *A random polynomial with multiplicative
coefficients is almost surely irreducible* (`arXiv:2511.04240`,
`Fekete_Polynomial.tex`).

## Main declarations

* `rootsModCount`, `doubleRootsModCount`: modular root counts
  $B_P(q)$ and double-root counts $\widetilde{B}_P(q)$ in $\mathbb{F}_q$ (totalized to `0` at
  $q = 0$), with `_def` and `@[simp]` zero lemmas and prime/square bounds.
* `distinctIrredFactors`, `squarefreeRadical`: distinct
  positive-degree normalized irreducible factors of $P \in \mathbb{Z}[x]$ and the squarefree
  radical $\widetilde{P}$, plus the primitive unit-constant-term power dichotomy
  `Papers.arxiv_2511_04240.irreducible_or_exists_pow_of_card_one`.
* `Papers.arxiv_2511_04240.instNumberFieldAdjoinRoot`, `Papers.arxiv_2511_04240.finrank_adjoinRoot`,
  `Papers.arxiv_2511_04240.natAbs_discr_le_mahlerMeasure`,
  `Papers.arxiv_2511_04240.numberField_discr_dvd_polynomial_discr`,
  `Papers.arxiv_2511_04240.exists_const_log_discr_le`: number field $K_Q = \mathbb{Q}(\alpha)$,
  Mahler-measure polynomial discriminant bound, Nakagawa/Dedekind divisibility
  $\Delta_{K_Q} \mid \Delta_Q$, and logarithmic discriminant bounds for $\widetilde{P}$ and $K_Q$.
* `Papers.arxiv_2511_04240.natCard_heightOneSpectrum_absNorm_eq`,
  `rootsModCount_eq_sum_natCard_heightOneSpectrum`: prime-ideal / modular-root
  correspondence (repaired Lemma `lm:A-B` with `¬ (q : ℤ) ∣ P.leadingCoeff`).
* `Papers.arxiv_2511_04240.not_lm_A_B_without_not_dvd_leadingCoeff`: explicit counterexample
  (`P = 2 * X + 1`, `q = 2`) showing `lm:A-B` fails without `¬ (q : ℤ) ∣ P.leadingCoeff`.

## Source correspondence

Corresponds to `Fekete_Polynomial.tex`:
* Section 2 (`\label{sc:PIT}`, lines 351–358): `Papers.arxiv_2511_04240.rootsModCount` ($B_P(q)$),
  `Papers.arxiv_2511_04240.squarefreeRadical` ($\widetilde{P}$), and
  `AdjoinRoot (Q.map (Int.castRingHom ℚ))` ($K_Q$).
* Lemma `\label{lm:A-B}` (equation `\label{eq:A-B}`, lines 399–405):
  `Papers.arxiv_2511_04240.rootsModCount_eq_sum_natCard_heightOneSpectrum` (repaired) and
  `Papers.arxiv_2511_04240.not_lm_A_B_without_not_dvd_leadingCoeff` (erratum counterexample).
* Proof of Proposition `\label{pr:number-distinct-factors}` (lines 416–426):
  `Papers.arxiv_2511_04240.natAbs_discr_le_mahlerMeasure`,
  `Papers.arxiv_2511_04240.numberField_discr_dvd_polynomial_discr`, and
  `Papers.arxiv_2511_04240.exists_const_log_discr_le`.
-/

@[expose] public section

open Polynomial
open scoped Matrix NumberField

namespace Papers.arxiv_2511_04240

/-! ### 1. Root Counting in `ZMod q` -/

section RootCounting

/-- Number of distinct roots of `P : ℤ[X]` in `ZMod q`, corresponding to `B_P(q)` (totalized to
`0` at `q = 0`). -/
noncomputable def rootsModCount (P : ℤ[X]) (q : ℕ) : ℕ :=
  if hq : q = 0 then 0
  else let : NeZero q := ⟨hq⟩
       (Finset.univ.filter fun a : ZMod q ↦ (P.map (Int.castRingHom (ZMod q))).eval a = 0).card

/-- Definitional characterization of `rootsModCount` for `NeZero q`. -/
theorem rootsModCount_def (P : ℤ[X]) (q : ℕ) [NeZero q] : rootsModCount P q =
    (Finset.univ.filter fun a : ZMod q ↦ (P.map (Int.castRingHom (ZMod q))).eval a = 0).card :=
  dite_eq_right (NeZero.ne q)

/-- At `q = 0`, `rootsModCount` evaluates to `0`. -/
@[simp] theorem rootsModCount_zero (P : ℤ[X]) : rootsModCount P 0 = 0 := dite_eq_left rfl

/-- Trivial cardinality bound `rootsModCount P q ≤ q`. -/
theorem rootsModCount_le_card (P : ℤ[X]) (q : ℕ) : rootsModCount P q ≤ q := by
  by_cases hq : q = 0
  · subst hq; simp
  · let : NeZero q := ⟨hq⟩; rw [rootsModCount_def]
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, ZMod.card])

/-- For prime `q`, if `P mod q ≠ 0`, then `rootsModCount P q ≤ P.natDegree`. -/
theorem rootsModCount_le_natDegree_of_map_ne_zero {P : ℤ[X]} {q : ℕ} (hq : Nat.Prime q)
    (hmap : P.map (Int.castRingHom (ZMod q)) ≠ 0) : rootsModCount P q ≤ P.natDegree := by
  let : Fact (Nat.Prime q) := ⟨hq⟩; rw [rootsModCount_def]
  exact (Finset.card_le_card (t := (P.map (Int.castRingHom (ZMod q))).roots.toFinset)
    fun a ha ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap).mpr
      (Finset.mem_filter.mp ha).2)).trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le (p := P))))

/-- For prime `q`, if `¬ (q : ℤ) ∣ P.leadingCoeff`, then
`rootsModCount P q ≤ P.natDegree`. -/
theorem rootsModCount_le_natDegree_of_not_dvd_leadingCoeff {P : ℤ[X]} {q : ℕ}
    (hq : Nat.Prime q) (hlc : ¬ (q : ℤ) ∣ P.leadingCoeff) :
    rootsModCount P q ≤ P.natDegree :=
  rootsModCount_le_natDegree_of_map_ne_zero hq fun h0 ↦ hlc
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom,
        Polynomial.leadingCoeff] using congrArg (fun f : (ZMod q)[X] ↦ f.coeff P.natDegree) h0))

/-- Number of common roots of `P` and `P'` in `ZMod q`, corresponding to `\widetilde{B}_P(q)`
(totalized to `0` at `q = 0`). -/
noncomputable def doubleRootsModCount (P : ℤ[X]) (q : ℕ) : ℕ :=
  if hq : q = 0 then 0
  else let : NeZero q := ⟨hq⟩
       (Finset.univ.filter fun a : ZMod q ↦
         (P.map (Int.castRingHom (ZMod q))).eval a = 0 ∧
           (P.derivative.map (Int.castRingHom (ZMod q))).eval a = 0).card

/-- Definitional characterization of `doubleRootsModCount` for `NeZero q`. -/
theorem doubleRootsModCount_def (P : ℤ[X]) (q : ℕ) [NeZero q] :
    doubleRootsModCount P q = (Finset.univ.filter fun a : ZMod q ↦
      (P.map (Int.castRingHom (ZMod q))).eval a = 0 ∧
        (P.derivative.map (Int.castRingHom (ZMod q))).eval a = 0).card :=
  dite_eq_right (NeZero.ne q)

/-- At `q = 0`, `doubleRootsModCount` evaluates to `0`. -/
@[simp] theorem doubleRootsModCount_zero (P : ℤ[X]) : doubleRootsModCount P 0 = 0 :=
  dite_eq_left rfl

/-- Every double root modulo `q` is a root modulo `q`. -/
theorem doubleRootsModCount_le_rootsModCount (P : ℤ[X]) (q : ℕ) :
    doubleRootsModCount P q ≤ rootsModCount P q := by
  by_cases hq : q = 0
  · subst hq; simp
  · let : NeZero q := ⟨hq⟩; rw [doubleRootsModCount_def, rootsModCount_def]
    exact Finset.card_le_card fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩

/-- For prime `q`, if `P = C c * Q ^ k` with `2 ≤ k`, then
`doubleRootsModCount P q = rootsModCount P q`. -/
theorem doubleRootsModCount_eq_rootsModCount_of_dvd_sq {P Q : ℤ[X]} {c : ℤ} {k q : ℕ}
    (hq : Nat.Prime q) (hk : 2 ≤ k) (hP : P = Polynomial.C c * Q ^ k) :
    doubleRootsModCount P q = rootsModCount P q := by
  let : Fact (Nat.Prime q) := ⟨hq⟩; rw [doubleRootsModCount_def, rootsModCount_def]
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro ha; subst hP
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Int.coe_castRingHom] at ha
  rw [derivative_C_mul, derivative_pow]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Int.coe_castRingHom]
  rcases mul_eq_zero.mp ha with hc0 | hQa
  · simp [hc0]
  · rw [(pow_eq_zero_iff (by omega)).mp hQa, zero_pow (by omega), mul_zero, zero_mul, mul_zero]

end RootCounting

/-! ### 2. Distinct Non-Constant Irreducible Factors and Squarefree Radical -/

section IrredFactors

/-- Finset of distinct non-constant normalized irreducible factors of `P : ℤ[X]`. -/
noncomputable def distinctIrredFactors (P : ℤ[X]) : Finset ℤ[X] :=
  ((UniqueFactorizationMonoid.normalizedFactors P).toFinset).filter fun Q ↦ 0 < Q.natDegree

/-- Definitional unfolding of `distinctIrredFactors`. -/
theorem distinctIrredFactors_def (P : ℤ[X]) : distinctIrredFactors P =
    ((UniqueFactorizationMonoid.normalizedFactors P).toFinset).filter fun Q ↦ 0 < Q.natDegree :=
  rfl

/-- Squarefree radical `\widetilde{P}`: the product of `distinctIrredFactors P`. -/
noncomputable def squarefreeRadical (P : ℤ[X]) : ℤ[X] := ∏ Q ∈ distinctIrredFactors P, Q

/-- Definitional unfolding of `squarefreeRadical`. -/
theorem squarefreeRadical_def (P : ℤ[X]) :
    squarefreeRadical P = ∏ Q ∈ distinctIrredFactors P, Q := rfl

/-- Any irreducible `Q : ℤ[X]` with `0 < Q.natDegree` is primitive. -/
theorem isPrimitive_of_irreducible_of_natDegree_pos {Q : ℤ[X]} (hQ : Irreducible Q)
    (hdeg : 0 < Q.natDegree) : Q.IsPrimitive := by
  rcases hQ.isUnit_or_isUnit Q.eq_C_content_mul_primPart with hu | hu
  · exact Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
      isUnit_of_dvd_unit ((Polynomial.dvd_content_iff_C_dvd).mpr hr) (Polynomial.isUnit_C.mp hu)
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [Q.natDegree_primPart] at this; omega

/-- Every `Q ∈ distinctIrredFactors P` is irreducible, primitive, has positive degree, and
divides `P`. -/
theorem mem_distinctIrredFactors_spec {P Q : ℤ[X]} (hQ : Q ∈ distinctIrredFactors P) :
    Irreducible Q ∧ Q.IsPrimitive ∧ 0 < Q.natDegree ∧ Q ∣ P := by
  rw [distinctIrredFactors_def, Finset.mem_filter, Multiset.mem_toFinset] at hQ
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ.1
  exact ⟨hirr, isPrimitive_of_irreducible_of_natDegree_pos hirr hQ.2, hQ.2,
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ.1⟩

/-- Every `Q ∈ distinctIrredFactors P` is irreducible. -/
theorem irreducible_of_mem_distinctIrredFactors {P Q : ℤ[X]}
    (hQ : Q ∈ distinctIrredFactors P) : Irreducible Q := (mem_distinctIrredFactors_spec hQ).1

/-- Every `Q ∈ distinctIrredFactors P` has positive `natDegree`. -/
theorem natDegree_pos_of_mem_distinctIrredFactors {P Q : ℤ[X]}
    (hQ : Q ∈ distinctIrredFactors P) : 0 < Q.natDegree :=
  (mem_distinctIrredFactors_spec hQ).2.2.1

/-- Every `Q ∈ distinctIrredFactors P` is primitive. -/
theorem isPrimitive_of_mem_distinctIrredFactors {P Q : ℤ[X]}
    (hQ : Q ∈ distinctIrredFactors P) : Q.IsPrimitive := (mem_distinctIrredFactors_spec hQ).2.1

/-- For `P ≠ 0`, `squarefreeRadical P` divides `P`. -/
theorem squarefreeRadical_dvd {P : ℤ[X]} (hP : P ≠ 0) : squarefreeRadical P ∣ P := by
  rw [squarefreeRadical_def, Finset.prod_eq_multiset_prod]
  have hle : (distinctIrredFactors P).val ≤ UniqueFactorizationMonoid.normalizedFactors P :=
    Multiset.le_iff_count.mpr fun Q ↦ by
      by_cases h : Q ∈ distinctIrredFactors P
      · have := Multiset.count_eq_one_of_mem (distinctIrredFactors P).nodup h
        have := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1); omega
      · rw [Multiset.count_eq_zero.mpr h]; exact Nat.zero_le _
  exact (by simpa using Multiset.prod_dvd_prod_of_le hle : ((distinctIrredFactors P).val.map
    id).prod ∣ (UniqueFactorizationMonoid.normalizedFactors P).prod).trans
    (UniqueFactorizationMonoid.prod_normalizedFactors hP).dvd

/-- For `P ≠ 0`, `squarefreeRadical P ≠ 0`. -/
theorem squarefreeRadical_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : squarefreeRadical P ≠ 0 :=
  ne_zero_of_dvd_ne_zero hP (squarefreeRadical_dvd hP)

/-- For `P ≠ 0`, `(squarefreeRadical P).natDegree ≤ P.natDegree`. -/
theorem natDegree_squarefreeRadical_le {P : ℤ[X]} (hP : P ≠ 0) :
    (squarefreeRadical P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_le_of_dvd (squarefreeRadical_dvd hP) hP

/-- For `P ≠ 0`, `(squarefreeRadical P).leadingCoeff ∣ P.leadingCoeff`. -/
theorem leadingCoeff_squarefreeRadical_dvd {P : ℤ[X]} (hP : P ≠ 0) :
    (squarefreeRadical P).leadingCoeff ∣ P.leadingCoeff :=
  Polynomial.leadingCoeff_dvd_leadingCoeff (squarefreeRadical_dvd hP)

/-- The degree of `squarefreeRadical P` equals the sum of degrees of `distinctIrredFactors P`. -/
theorem sum_natDegree_distinctIrredFactors (P : ℤ[X]) :
    ∑ Q ∈ distinctIrredFactors P, Q.natDegree = (squarefreeRadical P).natDegree := by
  rw [squarefreeRadical_def, Polynomial.natDegree_prod _ _ fun Q hQ ↦
    (irreducible_of_mem_distinctIrredFactors hQ).ne_zero]

/-- For `P ≠ 0`, `(distinctIrredFactors P).card ≤ P.natDegree`. -/
theorem card_distinctIrredFactors_le_natDegree {P : ℤ[X]} (hP : P ≠ 0) :
    (distinctIrredFactors P).card ≤ P.natDegree :=
  ((Finset.card_eq_sum_ones _).trans_le (Finset.sum_le_sum fun _ hQ ↦
    natDegree_pos_of_mem_distinctIrredFactors hQ)).trans
    ((sum_natDegree_distinctIrredFactors P).le.trans (natDegree_squarefreeRadical_le hP))

/-- Every non-constant `P : ℤ[X]` has at least one factor in `distinctIrredFactors P`. -/
theorem one_le_card_distinctIrredFactors {P : ℤ[X]} (hdeg : 0 < P.natDegree) :
    1 ≤ (distinctIrredFactors P).card := by
  have hP : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  by_contra hlt; have hempty : distinctIrredFactors P = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hP
  have hprod_deg : (UniqueFactorizationMonoid.normalizedFactors P).prod.natDegree = 0 := by
    rw [Polynomial.natDegree_multiset_prod _
      (UniqueFactorizationMonoid.zero_notMem_normalizedFactors P)]
    refine Multiset.sum_eq_zero fun n hn ↦ ?_
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hn; by_contra hQpos
    have hmem : Q ∈ distinctIrredFactors P :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hQ, Nat.pos_of_ne_zero hQpos⟩
    rw [hempty] at hmem; exact Finset.notMem_empty Q hmem
  have hle := Polynomial.natDegree_mul_le
    (p := (UniqueFactorizationMonoid.normalizedFactors P).prod) (q := (u : ℤ[X]))
  rw [hu, hprod_deg, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit] at hle; omega

/-- If `P ≠ 0`, `P.eval 0 = 1`, and `(distinctIrredFactors P).card = 1`, then
either `P` is irreducible or `P = ± Q ^ k` for some irreducible `Q : ℤ[X]` and `k ≥ 2`. -/
theorem irreducible_or_exists_pow_of_card_one {P : ℤ[X]} (hP : P ≠ 0) (hev0 : P.eval 0 = 1)
    (hcard : (distinctIrredFactors P).card = 1) :
    Irreducible P ∨
      ∃ Q : ℤ[X], Irreducible Q ∧ ∃ k : ℕ, 2 ≤ k ∧ (P = Q ^ k ∨ P = - Q ^ k) := by
  have hP_prim : P.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
    isUnit_of_dvd_one (by simpa [Polynomial.coeff_zero_eq_eval_zero, hev0] using
      (Polynomial.C_dvd_iff_dvd_coeff r P).mp hr 0)
  obtain ⟨Q, hQ_s⟩ := Finset.card_eq_one.mp hcard
  have hQ_mem : Q ∈ distinctIrredFactors P := by rw [hQ_s]; simp
  have hQ_irr := irreducible_of_mem_distinctIrredFactors hQ_mem
  have hnf_eq : ∀ F ∈ UniqueFactorizationMonoid.normalizedFactors P, F = Q := fun F hF ↦ by
    have hF_prim := Polynomial.isPrimitive_of_dvd hP_prim
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hF)
    have hF_pos : 0 < F.natDegree := by_contra fun hle ↦ by
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : F.natDegree = 0)
      exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor F hF).not_isUnit (hc ▸
        Polynomial.isUnit_C.mpr (by
          simpa [Polynomial.isPrimitive_iff_isUnit_of_C_dvd, hc] using hF_prim c (hc ▸ dvd_rfl)))
    have hF_mem : F ∈ distinctIrredFactors P :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hF, hF_pos⟩
    rw [hQ_s, Finset.mem_singleton] at hF_mem; exact hF_mem
  set k := (UniqueFactorizationMonoid.normalizedFactors P).count Q
  have hnf_rep : UniqueFactorizationMonoid.normalizedFactors P = Multiset.replicate k Q :=
    Multiset.ext.mpr fun F ↦ by
      by_cases hFQ : F = Q
      · subst hFQ; simp [k]
      · rw [Multiset.count_eq_zero.mpr fun h ↦ hFQ (hnf_eq F h), Multiset.count_replicate,
          ite_eq_right (Ne.symm hFQ)]
  have hk_pos : 1 ≤ k :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ_mem).1)
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hP
  rw [hnf_rep, Multiset.prod_replicate] at hu
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rcases Int.isUnit_iff.mp hc_unit with rfl | rfl
  · have hPQ : P = Q ^ k := by rw [← hu, ← hc_eq, map_one, mul_one]
    exact if hk1 : k = 1 then Or.inl (by rw [hPQ, hk1, pow_one]; exact hQ_irr)
      else Or.inr ⟨Q, hQ_irr, k, by omega, Or.inl hPQ⟩
  · have hPQ : P = - Q ^ k := by rw [← hu, ← hc_eq, map_neg, map_one, mul_neg, mul_one]
    exact if hk1 : k = 1 then Or.inl (by
        rw [hPQ, hk1, pow_one]
        exact Associated.irreducible (⟨(-1 : ℤ[X]ˣ), by simp⟩ : Associated Q (-Q)) hQ_irr)
      else Or.inr ⟨Q, hQ_irr, k, by omega, Or.inr hPQ⟩

/-- Under the hypotheses of `irreducible_or_exists_pow_of_card_one`, if `P` is reducible, then
`doubleRootsModCount P q = rootsModCount P q` for every prime `q`. -/
theorem doubleRootsModCount_eq_rootsModCount_of_not_irreducible_card_one {P : ℤ[X]}
    (hP : P ≠ 0) (hev0 : P.eval 0 = 1) (hcard : (distinctIrredFactors P).card = 1)
    (hnirr : ¬ Irreducible P) {q : ℕ} (hq : Nat.Prime q) :
    doubleRootsModCount P q = rootsModCount P q := by
  rcases irreducible_or_exists_pow_of_card_one hP hev0 hcard with h | ⟨Q, _, k, hk, rfl | rfl⟩
  · exact absurd h hnirr
  · exact doubleRootsModCount_eq_rootsModCount_of_dvd_sq (Q := Q) hq hk (c := 1) (by simp)
  · exact doubleRootsModCount_eq_rootsModCount_of_dvd_sq (Q := Q) hq hk (c := -1) (by simp)

end IrredFactors

/-! ### 3. The Number Field `K_Q = AdjoinRoot (Q.map (Int.castRingHom ℚ))` -/

section AdjoinNumberField

/-- By Gauss's lemma, if `Q : ℤ[X]` is irreducible of positive degree, then
`Q.map (Int.castRingHom ℚ)` is irreducible over `ℚ`. -/
theorem irreducible_map_rat_of_irreducible {Q : ℤ[X]} (hQ : Irreducible Q)
    (hdeg : 0 < Q.natDegree) : Irreducible (Q.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (isPrimitive_of_irreducible_of_natDegree_pos hQ hdeg)).mp hQ

/-- If `Q ∈ distinctIrredFactors P` (`P ≠ 0`), then `Q.map (Int.castRingHom ℚ)` is irreducible
over `ℚ`. -/
theorem irreducible_map_rat_of_mem_distinctIrredFactors {P Q : ℤ[X]}
    (hQ : Q ∈ distinctIrredFactors P) : Irreducible (Q.map (Int.castRingHom ℚ)) :=
  irreducible_map_rat_of_irreducible (irreducible_of_mem_distinctIrredFactors hQ)
    (natDegree_pos_of_mem_distinctIrredFactors hQ)

/-- `AdjoinRoot (Q.map (Int.castRingHom ℚ))` is a `NumberField` whenever
`Q.map (Int.castRingHom ℚ)` is irreducible. -/
instance instNumberFieldAdjoinRoot (Q : ℤ[X])
    [hQ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))] :
    NumberField (AdjoinRoot (Q.map (Int.castRingHom ℚ))) where
  to_charZero := charZero_of_injective_algebraMap
    (algebraMap ℚ (AdjoinRoot (Q.map (Int.castRingHom ℚ)))).injective
  to_finiteDimensional :=
    (AdjoinRoot.powerBasis (f := Q.map (Int.castRingHom ℚ)) hQ.out.ne_zero).finite

/-- The degree of `AdjoinRoot (Q.map (Int.castRingHom ℚ))` over `ℚ` equals `Q.natDegree`. -/
theorem finrank_adjoinRoot (Q : ℤ[X])
    [hQ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))] :
    Module.finrank ℚ (AdjoinRoot (Q.map (Int.castRingHom ℚ))) = Q.natDegree := by
  have hne : Q.map (Int.castRingHom ℚ) ≠ 0 := hQ.out.ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim hne,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]

end AdjoinNumberField

/-! ### 4. Mahler-Measure Discriminant Bound and Nakagawa's Order -/

section DiscriminantBounds

private lemma discr_map_of_leadingCoeff_ne_zero {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] (φ : R →+* S) {f : R[X]} (hdeg : 0 < f.natDegree)
    (hlc : φ f.leadingCoeff ≠ 0) : (f.map φ).discr = φ f.discr := by
  have hm := Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hlc
  have h1 := Polynomial.resultant_deriv (f := f) (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)
  have h2 := Polynomial.resultant_deriv (f := f.map φ)
    (Polynomial.natDegree_pos_iff_degree_pos.mp (hm ▸ hdeg))
  rw [hm, Polynomial.derivative_map, Polynomial.resultant_map_map, h1, map_mul, map_mul, map_pow,
    map_neg, map_one, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc] at h2
  have h3 : (-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2) * (φ f.leadingCoeff *
      (f.map φ).discr) = (-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      (φ f.leadingCoeff * φ f.discr) := by rw [← mul_assoc, ← mul_assoc]; exact h2.symm
  exact mul_left_cancel₀ hlc (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h3)

private lemma eval_derivative_C_mul_prod_linear {E : Type*} [CommRing E] {a : E} {m : ℕ}
    (α : Fin m → E) (i : Fin m) :
    (C a * ∏ j : Fin m, (X - C (α j))).derivative.eval (α i) =
      a * ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  rw [derivative_C_mul, Polynomial.derivative_prod_finset, eval_mul, eval_C,
    ← Polynomial.coe_evalRingHom, map_sum]; congr 1; rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp only [Polynomial.coe_evalRingHom, eval_mul, eval_prod]
    exact mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (by simp)) _
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma discr_eq_leadingCoeff_pow_mul_prod_Ioi_sq {E : Type*} [Field E]
    {f : E[X]} (hf : f ≠ 0) {m : ℕ} (hm : f.natDegree = m) (hdeg : 0 < m) (hsplits : f.Splits)
    {α : Fin m → E} (hroots : f.roots = Multiset.ofList (List.ofFn α)) :
    f.discr = f.leadingCoeff ^ (2 * (m - 1)) *
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (α j - α i) ^ 2 := by
  subst hm
  have hev : ∀ i, f.derivative.eval (α i) =
      f.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (α i - α j) := fun i ↦ by
    have hf_fac : f = C f.leadingCoeff * ∏ j : Fin f.natDegree, (X - C (α j)) := by
      (conv_lhs => rw [hsplits.eq_prod_roots, hroots]); simp [List.prod_ofFn]
    (conv_lhs => rw [hf_fac]); exact eval_derivative_C_mul_prod_linear α i
  have hdiscr_sign : (-1 : E) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr =
      f.leadingCoeff ^ (2 * (f.natDegree - 1)) *
        ∏ i : Fin f.natDegree, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    apply mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf)
    rw [show f.leadingCoeff * ((-1 : E) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr) =
        f.resultant f.derivative f.natDegree (f.natDegree - 1) by
      rw [Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)]; ring]
    rw [Polynomial.resultant_eq_prod_eval f f.derivative (f.natDegree - 1)
      (Polynomial.natDegree_derivative_le (p := f)) hsplits, hroots, Multiset.map_coe,
      Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    change f.leadingCoeff ^ (f.natDegree - 1) * ∏ i, f.derivative.eval (α i) = _
    simp_rw [hev, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_succ',
      show (f.natDegree - 1) + f.natDegree = 2 * (f.natDegree - 1) + 1 by omega]
  have hoff : ∏ i : Fin f.natDegree, ∏ j ∈ Finset.univ.erase i, (α i - α j) =
      (-1 : E) ^ (f.natDegree * (f.natDegree - 1) / 2) *
        ∏ i : Fin f.natDegree, ∏ j ∈ Finset.Ioi i, (α j - α i) ^ 2 := by
    have hp := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag
      (fun i j : Fin f.natDegree ↦ α j - α i)
    simp_rw [show ∀ i : Fin f.natDegree, ({i} : Finset (Fin f.natDegree))ᶜ =
      Finset.univ.erase i from fun i ↦ by ext j; simp [ne_comm]] at hp
    rw [← hp]; simp_rw [show ∀ i j : Fin f.natDegree,
      (α i - α j) * (α j - α i) = (-1 : E) * (α j - α i) ^ 2 from fun i j ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    congr 2; simp_rw [Fin.card_Ioi, Fin.sum_univ_eq_sum_range (fun k ↦ f.natDegree - 1 - k)]
    rw [Finset.sum_range_reflect (fun k ↦ k) f.natDegree, Finset.sum_range_id]
  have hsq : ((-1 : E) ^ (f.natDegree * (f.natDegree - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [← one_mul f.discr, ← hsq, sq, mul_assoc, hdiscr_sign, hoff]
  rw [show ∀ a b c : E, b * (a * (b * c)) = a * (b ^ 2 * c) from fun _ _ _ ↦ by ring,
    hsq, one_mul]

private lemma prod_Ioi_cast {α : Type*} [CommMonoid α] {m n : ℕ} (h : m = n)
    (f : Fin n → Fin n → α) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f (Fin.cast h i) (Fin.cast h j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by subst h; rfl

private lemma norm_det_le_pow_of_entries_le_one {m : ℕ} (W : Matrix (Fin m) (Fin m) ℂ)
    (hW : ∀ i j : Fin m, ‖W i j‖ ≤ 1) : ‖W.det‖ ≤ (m : ℝ) ^ m := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
    fun σ _ ↦ ?_).trans ?_)
  · have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [Units.smul_def, zsmul_eq_mul, norm_mul, hsign, one_mul, norm_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hW (σ i) i)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact_mod_cast Nat.factorial_le_pow m

/-- **Mahler's discriminant inequality:** for any nonzero `R : ℤ[X]` with `m = R.natDegree ≥ 1`,
`|(discr R : ℝ)| ≤ m ^ (2 * m) * M(R) ^ (2 * m)`. -/
theorem natAbs_discr_le_mahlerMeasure {R : ℤ[X]} (hR : R ≠ 0) (hdeg : 0 < R.natDegree) :
    ((Polynomial.discr R).natAbs : ℝ) ≤
      (R.natDegree : ℝ) ^ (2 * R.natDegree) *
        (R.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * R.natDegree) := by
  set m : ℕ := R.natDegree; set Rℂ : ℂ[X] := R.map (Int.castRingHom ℂ)
  have hm_eq : Rℂ.natDegree = m :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) R
  have hsplits : Rℂ.Splits := IsAlgClosed.splits Rℂ
  let α : Fin m → ℂ := fun i ↦ Rℂ.roots.toList[i.val]'(by
    rw [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots, hm_eq]; exact i.isLt)
  have hroots_eq : Rℂ.roots = Multiset.ofList (List.ofFn α) := by
    rw [show List.ofFn α = Rℂ.roots.toList from List.ext_get (by
      simp [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots, hm_eq])
      (fun i _ _ ↦ by simp [α])]
    exact (Multiset.coe_toList _).symm
  have hlc : (Int.castRingHom ℂ) R.leadingCoeff ≠ 0 := by
    simpa using Polynomial.leadingCoeff_ne_zero.mpr hR
  have hdiscr_C : ((Polynomial.discr R : ℤ) : ℂ) = Rℂ.leadingCoeff ^ (2 * (m - 1)) *
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (α j - α i) ^ 2 := by
    simpa only [Int.coe_castRingHom] using
      (discr_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) hdeg hlc).symm.trans
        (discr_eq_leadingCoeff_pow_mul_prod_Ioi_sq
          ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hR)
          hm_eq hdeg hsplits hroots_eq)
  have hnorm_discr : ((Polynomial.discr R).natAbs : ℝ) =
      (‖Rℂ.leadingCoeff‖ ^ (m - 1) * ‖(Matrix.vandermonde α).det‖) ^ 2 := by
    have h1 := congrArg (‖·‖) hdiscr_C
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, norm_mul,
      norm_pow, norm_prod] at h1; simp_rw [norm_prod, norm_pow, Finset.prod_pow] at h1
    rw [h1, Matrix.det_vandermonde, norm_prod]; simp_rw [norm_prod]
    rw [mul_pow, ← pow_mul, mul_comm (m - 1) 2]
  let c : Fin m → ℝ := fun i ↦ max 1 ‖α i‖
  have hc_pos : ∀ i, 0 < c i := fun i ↦ zero_lt_one.trans_le (le_max_left 1 _)
  let W : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ α i ^ (j : ℕ) / (c i : ℂ) ^ (m - 1)
  have hvan : Matrix.vandermonde α = Matrix.diagonal (fun i ↦ ((c i : ℂ) ^ (m - 1))) * W := by
    ext i j; simp only [Matrix.vandermonde, Matrix.of_apply, Matrix.diagonal_mul, W]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hc_pos i).ne'))).symm
  have hW_entry : ∀ i j : Fin m, ‖W i j‖ ≤ 1 := fun i j ↦ by
    simp only [W, Matrix.of_apply, norm_div, norm_pow, Complex.norm_real]
    rw [Real.norm_of_nonneg (hc_pos i).le]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _)
      (by positivity)).trans ((div_le_div_of_nonneg_right (pow_le_pow_right₀ (le_max_left 1 _)
        (Nat.le_pred_of_lt j.isLt)) (by positivity)).trans
        (div_self (pow_ne_zero _ (hc_pos i).ne')).le)
  have hM_eq : Rℂ.mahlerMeasure = ‖Rℂ.leadingCoeff‖ * ∏ i : Fin m, c i := by
    (conv_lhs => rw [show Rℂ = C Rℂ.leadingCoeff * ∏ i : Fin m, (X - C (α i)) by
      (conv_lhs => rw [hsplits.eq_prod_roots, hroots_eq]); simp [List.prod_ofFn]])
    exact Polynomial.mahlerMeasure_C_mul_prod_X_sub_C Finset.univ Rℂ.leadingCoeff α
  have h1_le_M : 1 ≤ Rℂ.mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by
      rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _) R,
        Int.coe_castRingHom, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hR))
  have hbase_le : ‖Rℂ.leadingCoeff‖ ^ (m - 1) * ‖(Matrix.vandermonde α).det‖ ≤
      (m : ℝ) ^ m * Rℂ.mahlerMeasure ^ m := by
    rw [hvan, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
    simp_rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc_pos _).le]
    rw [Finset.prod_pow, ← mul_assoc, ← mul_pow, ← hM_eq]
    exact (mul_le_mul (pow_le_pow_right₀ h1_le_M (Nat.sub_le _ 1))
      (norm_det_le_pow_of_entries_le_one W hW_entry) (norm_nonneg _) (by positivity)).trans
      (mul_comm _ _).le
  rw [hnorm_discr, show (m : ℝ) ^ (2 * m) * Rℂ.mahlerMeasure ^ (2 * m) =
      ((m : ℝ) ^ m * Rℂ.mahlerMeasure ^ m) ^ 2 by ring]; gcongr

private lemma natDegree_pos_of_irreducible_map_rat {Q : ℤ[X]}
    (hQ : Irreducible (Q.map (Int.castRingHom ℚ))) : 0 < Q.natDegree := by
  by_contra h
  have hQ0 : (Q.map (Int.castRingHom ℚ)).natDegree = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) Q]; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0] at hQ
  rcases eq_or_ne ((Q.map (Int.castRingHom ℚ)).coeff 0) 0 with hc | hc
  · simp [hc] at hQ
  · exact hQ.not_isUnit (Polynomial.isUnit_C.mpr hc.isUnit)

private def hornerSeq (Q : ℤ[X]) {A : Type*} [CommRing A] (x : A) (k : ℕ) : A :=
  ∑ r ∈ Finset.range (k + 1), ((Q.coeff (Q.natDegree - r) : ℤ) : A) * x ^ (k - r)

private lemma hornerSeq_zero (Q : ℤ[X]) {A : Type*} [CommRing A] (x : A) :
    hornerSeq Q x 0 = ((Q.leadingCoeff : ℤ) : A) := by
  rw [hornerSeq, Finset.sum_range_one, Nat.sub_zero, pow_zero, mul_one]; rfl

private lemma hornerSeq_succ (Q : ℤ[X]) {A : Type*} [CommRing A] (x : A) (k : ℕ) :
    hornerSeq Q x (k + 1) =
      x * hornerSeq Q x k + ((Q.coeff (Q.natDegree - (k + 1)) : ℤ) : A) := by
  rw [hornerSeq, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hornerSeq, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [show k + 1 - r = (k - r) + 1 by have := Finset.mem_range.mp hr; omega, pow_succ']; ring

private lemma hornerSeq_natDegree (Q : ℤ[X]) {A : Type*} [CommRing A] (x : A) :
    hornerSeq Q x Q.natDegree = (Q.map (Int.castRingHom A)).eval x := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hornerSeq]
  simp only [Int.coe_castRingHom]
  rw [← Finset.sum_range_reflect (fun i ↦ ((Q.coeff i : ℤ) : A) * x ^ i) (Q.natDegree + 1)]
  exact Finset.sum_congr rfl fun r _ ↦ by simp

private lemma hornerSeq_mul_succ (Q : ℤ[X]) {A : Type*} [CommRing A] (x : A) (j k : ℕ) :
    hornerSeq Q x (j + 1) * hornerSeq Q x k = hornerSeq Q x j * hornerSeq Q x (k + 1) -
      ((Q.coeff (Q.natDegree - (k + 1)) : ℤ) : A) * hornerSeq Q x j +
      ((Q.coeff (Q.natDegree - (j + 1)) : ℤ) : A) * hornerSeq Q x k := by
  rw [hornerSeq_succ Q x j, hornerSeq_succ Q x k]; ring

private noncomputable def nakagawaElem (Q : ℤ[X]) (k : ℕ) :
    AdjoinRoot (Q.map (Int.castRingHom ℚ)) :=
  hornerSeq Q (AdjoinRoot.root (Q.map (Int.castRingHom ℚ))) k

private lemma nakagawaElem_natDegree (Q : ℤ[X]) : nakagawaElem Q Q.natDegree = 0 := by
  rw [nakagawaElem, hornerSeq_natDegree, Polynomial.eval_map,
    show Int.castRingHom (AdjoinRoot (Q.map (Int.castRingHom ℚ))) = (AdjoinRoot.of _).comp
      (Int.castRingHom ℚ) from RingHom.ext_int _ _, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

private noncomputable def nakagawaVec (Q : ℤ[X]) :
    Fin Q.natDegree → AdjoinRoot (Q.map (Int.castRingHom ℚ)) :=
  fun i ↦ if i.val = 0 then 1 else nakagawaElem Q i.val

private lemma nakagawaElem_mem_span {Q : ℤ[X]} (hdeg : 0 < Q.natDegree) :
    ∀ k ≤ Q.natDegree, nakagawaElem Q k ∈ Submodule.span ℤ (Set.range (nakagawaVec Q)) :=
  fun k hk ↦ by
  by_cases hk0 : k = 0
  · subst hk0; rw [nakagawaElem, hornerSeq_zero, ← zsmul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, hdeg⟩, by simp [nakagawaVec]⟩)
  · rcases lt_or_eq_of_le hk with hklt | rfl
    · exact Submodule.subset_span ⟨⟨k, hklt⟩, by simp [nakagawaVec, hk0]⟩
    · rw [nakagawaElem_natDegree]; exact Submodule.zero_mem _

private lemma nakagawaElem_mul_mem_span {Q : ℤ[X]} (hdeg : 0 < Q.natDegree) :
    ∀ j ≤ Q.natDegree, ∀ k ≤ Q.natDegree,
      nakagawaElem Q j * nakagawaElem Q k ∈ Submodule.span ℤ (Set.range (nakagawaVec Q)) := by
  intro j; induction j with
  | zero => intro _ k hk; rw [nakagawaElem, hornerSeq_zero, ← zsmul_eq_mul]
            exact Submodule.smul_mem _ _ (nakagawaElem_mem_span hdeg k hk)
  | succ j ih =>
    intro hj k hk; rcases lt_or_eq_of_le hk with hklt | rfl
    · simp only [nakagawaElem, hornerSeq_mul_succ]
      refine Submodule.add_mem _ (Submodule.sub_mem _ (ih (by omega) (k + 1) hklt) ?_) ?_ <;>
        (rw [← zsmul_eq_mul]
         exact Submodule.smul_mem _ _ (nakagawaElem_mem_span hdeg _ (by omega)))
    · rw [nakagawaElem_natDegree, mul_zero]; exact Submodule.zero_mem _

private noncomputable def nakagawaSubalgebra (Q : ℤ[X])
    (hdeg : 0 < Q.natDegree) : Subalgebra ℤ (AdjoinRoot (Q.map (Int.castRingHom ℚ))) where
  carrier := Submodule.span ℤ (Set.range (nakagawaVec Q))
  add_mem' := Submodule.add_mem _; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [eq_intCast, ← zsmul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, hdeg⟩, by simp [nakagawaVec]⟩)
  mul_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨i, rfl⟩ := hz
      induction hy using Submodule.span_induction with
      | mem _ hw =>
        obtain ⟨j, rfl⟩ := hw
        by_cases hi : i.val = 0
        · simp only [nakagawaVec, hi, ↓reduceIte, one_mul]; exact Submodule.subset_span ⟨j, rfl⟩
        · by_cases hj : j.val = 0
          · simp only [nakagawaVec, hj, ↓reduceIte, mul_one]; exact Submodule.subset_span ⟨i, rfl⟩
          · simp only [nakagawaVec, hi, hj, ↓reduceIte]
            exact nakagawaElem_mul_mem_span hdeg i.val i.isLt.le j.val j.isLt.le
      | zero => simp
      | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
      | smul _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
    | zero => simp
    | add _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
    | smul _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a

private lemma nakagawaSubalgebra_isIntegral (Q : ℤ[X])
    (hQ : Irreducible (Q.map (Int.castRingHom ℚ)))
    {x : AdjoinRoot (Q.map (Int.castRingHom ℚ))}
    (hx : x ∈ nakagawaSubalgebra Q (natDegree_pos_of_irreducible_map_rat hQ)) :
    IsIntegral ℤ x := by
  let S := nakagawaSubalgebra Q (natDegree_pos_of_irreducible_map_rat hQ)
  have : Module.Finite ℤ (Submodule.span ℤ (Set.range (nakagawaVec Q))) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range _)
  have : Module.Finite ℤ S := Module.Finite.of_surjective
    ({ toFun := fun z ↦ ⟨z.1, z.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Submodule.span ℤ (Set.range (nakagawaVec Q)) →ₗ[ℤ] S) fun z ↦ ⟨⟨z.1, z.2⟩, rfl⟩
  exact (isIntegral_of_noetherian (inferInstance : IsNoetherian ℤ S) ⟨x, hx⟩).map S.val

private lemma polynomial_discr_eq_nakagawaVec_discr (Q : ℤ[X])
    [hQ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))] :
    ((Polynomial.discr Q : ℤ) : ℚ) = Algebra.discr ℚ (nakagawaVec Q) ∧
      Algebra.discr ℚ (nakagawaVec Q) ≠ 0 := by
  have hdeg := natDegree_pos_of_irreducible_map_rat hQ.out
  set m : ℕ := Q.natDegree; set Qℚ : ℚ[X] := Q.map (Int.castRingHom ℚ)
  set K := AdjoinRoot Qℚ; have hQℚ_ne : Qℚ ≠ 0 := hQ.out.ne_zero
  let pb := AdjoinRoot.powerBasis hQℚ_ne
  have hpb_dim : pb.dim = m := by
    rw [AdjoinRoot.powerBasis_dim hQℚ_ne,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) Q]
  let b_pb : Module.Basis (Fin m) ℚ K := pb.basis.reindex (finCongr hpb_dim)
  let P : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if j.val ≤ i.val then (Q.coeff (m - (i.val - j.val)) : ℚ) else 0
  have hb_mulVec : nakagawaVec Q = P.map (algebraMap ℚ K) *ᵥ b_pb := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, P, Matrix.of_apply]
    have hbasis : ∀ j : Fin m, b_pb j = AdjoinRoot.root Qℚ ^ j.val := fun j ↦ by
      dsimp only [b_pb]; rw [Module.Basis.coe_reindex]; dsimp
      rw [pb.basis_eq_pow]; exact congrArg (· ^ j.val) (AdjoinRoot.powerBasis_gen hQℚ_ne)
    simp_rw [hbasis]
    by_cases hi0 : i.val = 0
    · simp only [nakagawaVec, hi0, ↓reduceIte]; rw [Finset.sum_eq_single ⟨0, hdeg⟩] <;>
        simp +contextual [Fin.ext_iff]
    · simp only [nakagawaVec, hi0, ↓reduceIte, nakagawaElem, hornerSeq]; symm
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ algebraMap ℚ K (if j ≤ i.val then
          (Q.coeff (m - (i.val - j)) : ℚ) else 0) * AdjoinRoot.root Qℚ ^ j) m,
        ← Finset.sum_subset (Finset.range_mono (by omega : i.val + 1 ≤ m)) (fun k _ hk ↦ by
          simp [show ¬ k ≤ i.val by rw [Finset.mem_range] at hk; omega])]
      (conv_rhs => rw [← Finset.sum_range_reflect (fun r ↦
        ((Q.coeff (m - r) : ℤ) : K) * AdjoinRoot.root Qℚ ^ (i.val - r)) (i.val + 1)])
      exact Finset.sum_congr rfl fun r hr ↦ by
        have hr' : r ≤ i.val := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        simp [hr', show i.val - (i.val - r) = r by omega]
  have hP_lt : P.IsLowerTriangular := fun i j hij ↦ by
    have : i.val < j.val := hij; simp only [P, Matrix.of_apply]
    split_ifs <;> [omega; rfl; omega; rfl]
  have hP_det : P.det = (Q.leadingCoeff : ℚ) ^ (m - 1) := by
    rw [Matrix.det_of_isLowerTriangular P hP_lt]
    have hdiag : ∀ i : Fin m, P i i = if i.val = 0 then 1 else (Q.leadingCoeff : ℚ) := fun i ↦
      by by_cases hi : i.val = 0 <;> simp [P, hi]; rfl
    simp_rw [hdiag, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]; congr 1
    have hc := Finset.card_filter_add_card_filter_not (p := fun i : Fin m ↦ i.val = 0)
      (s := Finset.univ)
    rw [show (Finset.univ.filter fun i : Fin m ↦ i.val = 0) = {⟨0, hdeg⟩} by
      ext i; simp [Fin.ext_iff], Finset.card_singleton, Finset.card_fin] at hc; omega
  let e : Fin m ≃ (K →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card, finrank_adjoinRoot Q])
  let α : Fin m → ℂ := fun i ↦ e i pb.gen
  have hroots : (Q.map (Int.castRingHom ℂ)).roots = Multiset.ofList (List.ofFn α) := by
    have hnodup : (Multiset.ofList (List.ofFn α)).Nodup := Multiset.coe_nodup.mpr
      (List.nodup_ofFn.mpr fun i j hij ↦ e.injective (pb.algHom_ext hij))
    refine (Multiset.eq_of_le_of_card_le (Multiset.le_iff_subset hnodup |>.mpr fun z hz ↦ ?_)
      ?_).symm
    · simp only [Multiset.mem_coe, List.mem_ofFn, α] at hz; obtain ⟨i, rfl⟩ := hz
      rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr
        (fun h ↦ hQℚ_ne (by simp [Qℚ, h]))), Polynomial.IsRoot.def,
        show Q.map (Int.castRingHom ℂ) = Qℚ.map (algebraMap ℚ ℂ) from by ext; simp [Qℚ],
        Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply]
      simp [show Polynomial.aeval pb.gen Qℚ = 0 from by
        rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root Qℚ]
    · rw [Multiset.coe_card, List.length_ofFn,
        ← (IsAlgClosed.splits (Q.map (Int.castRingHom ℂ))).natDegree_eq_card_roots,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) Q]
  have hQ_ne : Q ≠ 0 := fun h ↦ hQℚ_ne (by simp [Qℚ, h])
  have hdiscr_Q_pb : ((Polynomial.discr Q : ℤ) : ℚ) =
      (Q.leadingCoeff : ℚ) ^ (2 * (m - 1)) * Algebra.discr ℚ pb.basis := by
    have hQ_lc : (Int.castRingHom ℂ) Q.leadingCoeff ≠ 0 := by
      simpa using Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hC1 := discr_eq_leadingCoeff_pow_mul_prod_Ioi_sq
      ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hQ_ne)
      (Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) Q) hdeg
      (IsAlgClosed.splits _) hroots
    rw [discr_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) hdeg hQ_lc,
      Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _) Q] at hC1
    apply (algebraMap ℚ ℂ).injective
    have hpb_prod := (Algebra.discr_powerBasis_eq_prod ℚ ℂ pb
      ((finCongr hpb_dim).trans e)).trans (prod_Ioi_cast hpb_dim fun i j ↦ (α j - α i) ^ 2)
    rw [map_mul, map_pow]; erw [hpb_prod]; rw [eq_ratCast, Rat.cast_intCast]
    simpa only [map_intCast, Int.coe_castRingHom] using hC1
  have hdiscr_b : ((Polynomial.discr Q : ℤ) : ℚ) = Algebra.discr ℚ (nakagawaVec Q) := by
    rw [hb_mulVec, Algebra.discr_of_matrix_mulVec, hP_det, ← pow_mul, mul_comm (m - 1) 2,
      show Algebra.discr ℚ b_pb = Algebra.discr ℚ pb.basis from by
        dsimp only [b_pb]; rw [Module.Basis.coe_reindex, Algebra.discr_reindex], ← hdiscr_Q_pb]
  have hQ_lc : (Q.leadingCoeff : ℚ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  refine ⟨hdiscr_b, ?_⟩; rw [hb_mulVec, Algebra.discr_of_matrix_mulVec, hP_det]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hQ_lc)) (Algebra.discr_not_zero_of_basis ℚ b_pb)

private lemma nakagawa_transition_matrix_and_discr (Q : ℤ[X])
    [hQ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))] :
    ∃ D : ℤ, (Polynomial.discr Q : ℤ) =
        D ^ 2 * NumberField.discr (AdjoinRoot (Q.map (Int.castRingHom ℚ))) ∧ D ≠ 0 ∧
      ∀ x : 𝓞 (AdjoinRoot (Q.map (Int.castRingHom ℚ))),
        (D • x : AdjoinRoot (Q.map (Int.castRingHom ℚ))) ∈
          nakagawaSubalgebra Q (natDegree_pos_of_irreducible_map_rat hQ.out) := by
  classical
  set m : ℕ := Q.natDegree; set K := AdjoinRoot (Q.map (Int.castRingHom ℚ))
  obtain ⟨hdiscr_b, hdiscr_b_ne⟩ := polynomial_discr_eq_nakagawaVec_discr Q
  let I₀ : Module.Basis (Fin m) ℤ (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank,
        finrank_adjoinRoot Q]))
  let b₀ : Fin m → 𝓞 K := fun i ↦ ⟨nakagawaVec Q i,
    nakagawaSubalgebra_isIntegral Q hQ.out (Submodule.subset_span ⟨i, rfl⟩)⟩
  let T : Matrix (Fin m) (Fin m) ℤ := I₀.toMatrix b₀
  have hb₀_eq : b₀ = I₀ ᵥ* T.map (algebraMap ℤ (𝓞 K)) :=
    (Module.Basis.toMatrix_map_vecMul I₀ b₀).symm
  have hb_eq_K : nakagawaVec Q =
      (fun i ↦ (I₀ i : K)) ᵥ* (T.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) := by
    ext i; have h1 := congrArg (fun f : Fin m → 𝓞 K ↦ ((f i : 𝓞 K) : K)) hb₀_eq
    change nakagawaVec Q i = _ at h1
    simpa [Matrix.vecMul, dotProduct, NumberField.RingOfIntegers.coe_eq_algebraMap] using h1
  have hdiscr_I₀ : (NumberField.discr K : ℚ) = Algebra.discr ℚ (fun i ↦ (I₀ i : K)) := by
    have hloc : ⇑(I₀.localizationLocalization ℚ (nonZeroDivisors ℤ) K) =
        fun i ↦ (I₀ i : K) := funext fun i ↦ by
      simp [Module.Basis.localizationLocalization_apply,
        NumberField.RingOfIntegers.coe_eq_algebraMap]
    rw [← hloc, Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K I₀,
      NumberField.discr_eq_discr K I₀, eq_intCast]
  have hdiscr_Z : (Polynomial.discr Q : ℤ) = T.det ^ 2 * NumberField.discr K := by
    apply Int.cast_injective (α := ℚ)
    rw [hdiscr_b, hb_eq_K, Algebra.discr_of_matrix_vecMul, ← hdiscr_I₀,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp [T]
  refine ⟨T.det, hdiscr_Z, fun hT0 ↦ hdiscr_b_ne (by
    rw [← hdiscr_b]; exact_mod_cast (by rw [hdiscr_Z, hT0]; simp : Q.discr = 0)), fun x ↦ ?_⟩
  have hTdet_I₀ : ∀ j : Fin m, T.det • I₀ j = ∑ k : Fin m, T.adjugate k j • b₀ k :=
    fun j ↦ by
    have hb_k : ∀ k : Fin m, b₀ k = ∑ l : Fin m, T l k • I₀ l := fun k ↦ by
      have hk := congrFun hb₀_eq k
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, algebraMap_int_eq,
        Int.coe_castRingHom] at hk
      rw [hk]; exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm, zsmul_eq_mul]
    symm
    calc ∑ k : Fin m, T.adjugate k j • b₀ k
        = ∑ l : Fin m, (∑ k : Fin m, T l k * T.adjugate k j) • I₀ l := by
            simp_rw [hb_k, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ by
              rw [← Finset.sum_smul]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = ∑ l : Fin m, (if l = j then T.det else 0) • I₀ l := Finset.sum_congr rfl fun l _ ↦ by
            have hlj := congrFun (congrFun (Matrix.mul_adjugate T) l) j
            simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hlj
            rw [hlj, mul_ite, mul_one, mul_zero]
      _ = T.det • I₀ j := by simp
  rw [show (T.det • x : K) = ∑ j : Fin m, I₀.repr x j • ((T.det • I₀ j : 𝓞 K) : K) by
    change algebraMap (𝓞 K) K (T.det • x) = _; (conv_lhs => rw [← I₀.sum_repr x])
    simp only [map_zsmul, map_sum, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [show ((T.det • I₀ j : 𝓞 K) : K) = ∑ k : Fin m, T.adjugate k j • nakagawaVec Q k by
    change algebraMap (𝓞 K) K (T.det • I₀ j) = _
    rw [hTdet_I₀ j, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_zsmul]; rfl]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **Nakagawa / Dedekind discriminant divisibility:** for `Q : ℤ[X]` with
`Irreducible (Q.map (Int.castRingHom ℚ))`, `NumberField.discr K_Q ∣ Polynomial.discr Q`. -/
theorem numberField_discr_dvd_polynomial_discr (Q : ℤ[X])
    [hQ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))] :
    NumberField.discr (AdjoinRoot (Q.map (Int.castRingHom ℚ))) ∣ Polynomial.discr Q :=
  let ⟨D, hdiscr_Z, _⟩ := nakagawa_transition_matrix_and_discr Q
  ⟨D ^ 2, by rw [hdiscr_Z, mul_comm]⟩

/-- A polynomial `Q : ℤ[X]` irreducible over `ℚ` has nonzero discriminant. -/
theorem polynomial_discr_ne_zero_of_irreducible_map_rat (Q : ℤ[X])
    (hQ : Irreducible (Q.map (Int.castRingHom ℚ))) : Polynomial.discr Q ≠ 0 := by
  have : Fact (Irreducible (Q.map (Int.castRingHom ℚ))) := ⟨hQ⟩
  obtain ⟨D, hdiscr_Z, hD_ne, _⟩ := nakagawa_transition_matrix_and_discr Q; rw [hdiscr_Z]
  exact mul_ne_zero (pow_ne_zero 2 hD_ne)
    (NumberField.discr_ne_zero (AdjoinRoot (Q.map (Int.castRingHom ℚ))))

/-- **Logarithmic discriminant bound:** there exists an absolute constant `C > 0` such
that for every nonzero `P : ℤ[X]` with `P.natDegree ≤ d` (`2 ≤ d`) and `|P.coeff i| ≤ M`
(`1 ≤ M`), both `log max(|Δ(P̃)|, 1)` and every `log max(|Δ(K_Q)|, 1)` are bounded by
`C * deg * log (d * M)`. -/
theorem exists_const_log_discr_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℤ[X]) (d M : ℕ), P ≠ 0 → 2 ≤ d → 1 ≤ M → P.natDegree ≤ d →
        (∀ i : ℕ, |P.coeff i| ≤ M) →
        Real.log (max ((Polynomial.discr (squarefreeRadical P)).natAbs : ℝ) 1) ≤
          C * (d : ℝ) * Real.log ((d : ℝ) * (M : ℝ)) ∧
        ∀ Q ∈ distinctIrredFactors P,
          ∀ [Fact (Irreducible (Q.map (Int.castRingHom ℚ)))],
            Real.log
                (max |(NumberField.discr (AdjoinRoot (Q.map (Int.castRingHom ℚ))) : ℝ)| 1) ≤
              C * (Q.natDegree : ℝ) * Real.log ((d : ℝ) * (M : ℝ)) := by
  refine ⟨6, by norm_num, fun P d M hP hd hM hdeg hcoeff ↦ ?_⟩
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hM_real : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hdM_gt1 : (1 : ℝ) < (d : ℝ) * (M : ℝ) := by nlinarith
  have hlog_nn : 0 ≤ Real.log ((d : ℝ) * (M : ℝ)) := Real.log_nonneg hdM_gt1.le
  have hM_P : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 * (d : ℝ) * (M : ℝ) := by
    have hsupp : P.support.card ≤ d + 1 := (Finset.card_le_card fun i hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hi))).trans
      (by rw [Finset.card_range]; omega)
    refine (Polynomial.mahlerMeasure_map_intCast_le_sum_natAbs P).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (M : ℝ)) fun i _ ↦ by
        exact_mod_cast (by rw [Int.natCast_natAbs]; exact hcoeff i :
          ((P.coeff i).natAbs : ℤ) ≤ M)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hsupp' : (P.support.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hsupp
    exact (mul_le_mul_of_nonneg_right hsupp' (by positivity)).trans (by push_cast; nlinarith)
  have hbound_dvd : ∀ R : ℤ[X], R ≠ 0 → 0 < R.natDegree → R.natDegree ≤ d → R ∣ P →
      Real.log (max ((Polynomial.discr R).natAbs : ℝ) 1) ≤
        6 * (R.natDegree : ℝ) * Real.log ((d : ℝ) * (M : ℝ)) := fun R hR hRdeg hRd ⟨S, hPS⟩ ↦ by
    have hS : S ≠ 0 := fun h ↦ hP (by rw [hPS, h, mul_zero])
    have hMR := (Polynomial.le_mahlerMeasure_map_intCast_mul_left R hS).trans (hPS ▸ hM_P)
    have hMR_nn := Polynomial.mahlerMeasure_nonneg (R.map (Int.castRingHom ℂ))
    have h2dM : 2 * (d : ℝ) * (M : ℝ) ≤ ((d : ℝ) * (M : ℝ)) ^ 2 := by
      nlinarith [mul_le_mul hd_real hM_real zero_le_one (by positivity)]
    have hRd' : (R.natDegree : ℝ) ≤ (d : ℝ) * (M : ℝ) :=
      (by exact_mod_cast hRd : (R.natDegree : ℝ) ≤ d).trans
        (le_mul_of_one_le_right (by positivity) hM_real)
    have hdiscr_le : ((Polynomial.discr R).natAbs : ℝ) ≤
        ((d : ℝ) * (M : ℝ)) ^ (6 * R.natDegree) :=
      (natAbs_discr_le_mahlerMeasure hR hRdeg).trans <|
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hRd' _)
          (pow_le_pow_left₀ hMR_nn (hMR.trans h2dM) _) (by positivity) (by positivity)).trans_eq
          (by rw [← pow_mul, ← pow_add,
            show 2 * R.natDegree + 2 * (2 * R.natDegree) = 6 * R.natDegree by omega])
    exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (max_le hdiscr_le (one_le_pow₀ hdM_gt1.le))).trans_eq
      (by rw [Real.log_pow]; push_cast; ring)
  constructor
  · by_cases hrad_deg : 0 < (squarefreeRadical P).natDegree
    · exact (hbound_dvd _ (squarefreeRadical_ne_zero hP) hrad_deg
        ((natDegree_squarefreeRadical_le hP).trans hdeg) (squarefreeRadical_dvd hP)).trans
        (by gcongr; exact_mod_cast (natDegree_squarefreeRadical_le hP).trans hdeg)
    · have hset : distinctIrredFactors P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
        have := Finset.single_le_sum (f := fun Q : ℤ[X] ↦ Q.natDegree)
          (fun _ _ ↦ Nat.zero_le _) hQ
        rw [sum_natDegree_distinctIrredFactors] at this
        have := natDegree_pos_of_mem_distinctIrredFactors hQ; omega
      simp only [squarefreeRadical, hset, Finset.prod_empty, ← Polynomial.C_1, Polynomial.discr_C]
      norm_num; positivity
  · intro Q hQ _; obtain ⟨hQirr, _, hQdeg, hQdvd⟩ := mem_distinctIrredFactors_spec hQ
    have hnatAbs_le : (NumberField.discr (AdjoinRoot (Q.map (Int.castRingHom ℚ)))).natAbs ≤
        (Polynomial.discr Q).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (polynomial_discr_ne_zero_of_irreducible_map_rat Q
        (irreducible_map_rat_of_irreducible hQirr hQdeg)))
        (Int.natAbs_dvd_natAbs.mpr (numberField_discr_dvd_polynomial_discr Q))
    have habs_le : |(NumberField.discr (AdjoinRoot (Q.map (Int.castRingHom ℚ))) : ℝ)| ≤
        ((Polynomial.discr Q).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hnatAbs_le
    exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (max_le_max_right 1 habs_le)).trans
      (hbound_dvd Q hQirr.ne_zero hQdeg
        ((Polynomial.natDegree_le_of_dvd hQdvd hP).trans hdeg) hQdvd)

end DiscriminantBounds

/-! ### 5. Prime-Ideal / Modular Root Correspondence (Lemma `lm:A-B` and Errata) -/

section PrimeCounting

/-- For a number field `K` and a prime `q`, the number of height-one primes of `𝓞 K` with
absolute norm `q` equals the number of ring homomorphisms `𝓞 K →+* ZMod q`. -/
theorem natCard_heightOneSpectrum_absNorm_eq (K : Type*) [Field K] [NumberField K]
    {q : ℕ} (hq : Nat.Prime q) :
    Nat.card {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = q} =
      Nat.card (𝓞 K →+* ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hsurj : ∀ φ : 𝓞 K →+* ZMod q, Function.Surjective φ := fun φ z ↦
    ⟨(z.val : 𝓞 K), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let toFun : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = q} →
      (𝓞 K →+* ZMod q) := fun v ↦
    have hcard : Nat.card (𝓞 K ⧸ v.1.asIdeal) = q := (Ideal.absNorm_eq_natCard _).symm.trans v.2
    have : Finite (𝓞 K ⧸ v.1.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq.ne_zero)
    let _ : Fintype (𝓞 K ⧸ v.1.asIdeal) := Fintype.ofFinite _
    (ZMod.ringEquivOfPrime (𝓞 K ⧸ v.1.asIdeal) hq
      (by rw [← Nat.card_eq_fintype_card, hcard])).symm.toRingHom.comp (Ideal.Quotient.mk _)
  have hker : ∀ v, RingHom.ker (toFun v) = v.1.asIdeal :=
    fun v ↦ by ext x; simp [toFun, Ideal.Quotient.eq_zero_iff_mem]
  let invFun : (𝓞 K →+* ZMod q) →
      {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = q} := fun φ ↦
    ⟨⟨RingHom.ker φ, RingHom.ker_isPrime φ, fun hbot ↦ by
        have hqm : (q : 𝓞 K) ∈ RingHom.ker φ := by simp [RingHom.mem_ker]
        rw [hbot] at hqm; exact hq.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp hqm))⟩, by
      change Ideal.absNorm (RingHom.ker φ) = q
      rw [Ideal.absNorm_eq_natCard, Nat.card_congr
        (RingHom.quotientKerEquivOfSurjective (hsurj φ)).toEquiv, Nat.card_zmod]⟩
  refine Nat.card_congr ⟨toFun, invFun,
    fun v ↦ Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (hker v)), fun φ ↦ ?_⟩
  let θ := Ideal.Quotient.lift (RingHom.ker φ) (toFun (invFun φ))
    fun _ ha ↦ by rwa [← RingHom.mem_ker, hker (invFun φ)]
  ext x; have h1 : θ ((RingHom.quotientKerEquivOfSurjective (hsurj φ)).symm (φ x)) = φ x := by
    change (θ.comp (RingHom.quotientKerEquivOfSurjective (hsurj φ)).symm.toRingHom) (φ x) = φ x
    rw [← ZMod.natCast_zmod_val (φ x), map_natCast]
  rwa [RingHom.quotientKerEquivOfSurjective_symm_apply] at h1

private noncomputable def nakagawaInt (Q : ℤ[X])
    [hQ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))] {k : ℕ} (hk : k ≤ Q.natDegree) :
    𝓞 (AdjoinRoot (Q.map (Int.castRingHom ℚ))) :=
  ⟨nakagawaElem Q k, nakagawaSubalgebra_isIntegral Q hQ.out
    (nakagawaElem_mem_span (natDegree_pos_of_irreducible_map_rat hQ.out) k hk)⟩

private noncomputable def nakagawaD (Q : ℤ[X])
    [hQ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))] {q : ℕ}
    (hdiscr : ¬ (q : ℤ) ∣ Polynomial.discr Q) :
    {D : ℤ // (D : ZMod q) ≠ 0 ∧
      ∀ x : 𝓞 (AdjoinRoot (Q.map (Int.castRingHom ℚ))),
        (D • x : AdjoinRoot (Q.map (Int.castRingHom ℚ))) ∈
          nakagawaSubalgebra Q (natDegree_pos_of_irreducible_map_rat hQ.out)} :=
  have hex := nakagawa_transition_matrix_and_discr Q
  ⟨Classical.choose hex, fun h0 ↦ hdiscr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0 |>.trans
    ((dvd_pow_self _ two_ne_zero).trans ⟨NumberField.discr _, (Classical.choose_spec hex).1⟩)),
    (Classical.choose_spec hex).2.2⟩

private noncomputable def nakagawaRingHomOfRoot (Q : ℤ[X])
    [hQ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))] {q : ℕ} (hq : Nat.Prime q)
    (hdiscr : ¬ (q : ℤ) ∣ Polynomial.discr Q) (a : ZMod q)
    (ha : (Q.map (Int.castRingHom (ZMod q))).eval a = 0) :
    {φ : 𝓞 (AdjoinRoot (Q.map (Int.castRingHom ℚ))) →+* ZMod q //
      ∀ k (hk : k ≤ Q.natDegree), φ (nakagawaInt Q hk) = hornerSeq Q a k} := by
  have : Fact q.Prime := ⟨hq⟩; have hdeg := natDegree_pos_of_irreducible_map_rat hQ.out
  set m : ℕ := Q.natDegree; set K := AdjoinRoot (Q.map (Int.castRingHom ℚ))
  let S := nakagawaSubalgebra Q hdeg
  let bS : Fin m → S := fun i ↦ ⟨nakagawaVec Q i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hli_S : LinearIndependent ℤ bS :=
    ((by_contra fun hnot ↦ (polynomial_discr_eq_nakagawaVec_discr Q).2
      (Algebra.discr_zero_of_not_linearIndependent ℚ hnot) :
      LinearIndependent ℚ (nakagawaVec Q)).restrict_scalars' ℤ).of_comp S.val.toLinearMap
  have hspan_S : ⊤ ≤ Submodule.span ℤ (Set.range bS) := by
    rintro ⟨_, hx⟩ -
    induction hx using Submodule.span_induction with
    | mem _ hz => obtain ⟨i, rfl⟩ := hz; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ia ib => exact Submodule.add_mem _ ia ib
    | smul _ _ _ ia => exact Submodule.smul_mem _ _ ia
  let B : Module.Basis (Fin m) ℤ S := Module.Basis.mk hli_S hspan_S
  let v : Fin m → ZMod q := fun i ↦ if i.val = 0 then 1 else hornerSeq Q a i.val
  let f₀ : S →ₗ[ℤ] ZMod q := B.constr ℤ v
  let sElem (k : ℕ) (hk : k ≤ m) : S := ⟨nakagawaElem Q k, nakagawaElem_mem_span hdeg k hk⟩
  have hB0 : B ⟨0, hdeg⟩ = 1 :=
    Subtype.ext (by rw [Module.Basis.mk_apply]; simp [bS, nakagawaVec])
  have hf₀_elem : ∀ k (hk : k ≤ m), f₀ (sElem k hk) = hornerSeq Q a k := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; rw [show sElem 0 hk = Q.leadingCoeff • B ⟨0, hdeg⟩ from Subtype.ext (by
          rw [hB0]; simp [sElem, nakagawaElem, hornerSeq_zero, zsmul_eq_mul]),
        map_zsmul, B.constr_basis, hornerSeq_zero, zsmul_eq_mul]; simp [v]
    · rcases lt_or_eq_of_le hk with hklt | rfl
      · rw [show sElem k hk = B ⟨k, hklt⟩ from Subtype.ext (by
            rw [Module.Basis.mk_apply]; simp [sElem, bS, nakagawaVec, hk0]), B.constr_basis]
        simp [v, hk0]
      · rw [show sElem m hk = 0 from Subtype.ext (nakagawaElem_natDegree Q),
          map_zero, hornerSeq_natDegree, ha]
  have hf₀_mul : ∀ j (hj : j ≤ m) k (hk : k ≤ m),
      f₀ (sElem j hj * sElem k hk) = hornerSeq Q a j * hornerSeq Q a k := fun j ↦ by
    induction j with
    | zero => intro _ k hk; rw [show sElem 0 (Nat.zero_le m) * sElem k hk = Q.leadingCoeff •
        sElem k hk from Subtype.ext (by simp [sElem, nakagawaElem, hornerSeq_zero, zsmul_eq_mul]),
        map_zsmul, hf₀_elem k hk, hornerSeq_zero, zsmul_eq_mul]
    | succ j ih =>
      intro hj k hk; rcases lt_or_eq_of_le hk with hklt | rfl
      · rw [show sElem (j + 1) hj * sElem k hk = sElem j (by omega) * sElem (k + 1) hklt -
            Q.coeff (m - (k + 1)) • sElem j (by omega) + Q.coeff (m - (j + 1)) • sElem k hk from
          Subtype.ext (by simp [sElem, nakagawaElem, hornerSeq_mul_succ, zsmul_eq_mul, m]),
          map_add, map_sub, map_zsmul, map_zsmul, ih (by omega) (k + 1) hklt,
          hf₀_elem j (by omega), hf₀_elem k hk, hornerSeq_succ, hornerSeq_succ]
        simp only [zsmul_eq_mul]; ring
      · rw [show sElem (j + 1) hj * sElem m hk = 0 from Subtype.ext (by
          change nakagawaElem Q (j + 1) * nakagawaElem Q Q.natDegree = 0
          rw [nakagawaElem_natDegree, mul_zero]), map_zero, hornerSeq_natDegree, ha, mul_zero]
  have hf₀_one : f₀ 1 = 1 := by rw [← hB0, B.constr_basis]; simp [v]
  let ψ₀ : S →+* ZMod q :=
    { toFun := f₀, map_one' := hf₀_one, map_zero' := f₀.map_zero, map_add' := f₀.map_add
      map_mul' := fun x y ↦ by
        have hbasis : ∀ i j : Fin m, f₀ (bS i * bS j) = f₀ (bS i) * f₀ (bS j) := fun i j ↦ by
          rw [← Module.Basis.mk_apply hli_S hspan_S i, ← Module.Basis.mk_apply hli_S hspan_S j]
          by_cases hi : i.val = 0
          · rw [show B i = 1 from Subtype.ext (by rw [Module.Basis.mk_apply]; simp [bS,
              nakagawaVec, hi]), one_mul, hf₀_one, one_mul]
          · by_cases hj : j.val = 0
            · rw [show B j = 1 from Subtype.ext (by rw [Module.Basis.mk_apply]; simp [bS,
                nakagawaVec, hj]), mul_one, hf₀_one, mul_one]
            · rw [show B i * B j = sElem i.val i.isLt.le * sElem j.val j.isLt.le from Subtype.ext
                (by change (B i : K) * (B j : K) = _
                    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
                    simp [bS, sElem, nakagawaVec, hi, hj]),
                hf₀_mul i.val i.isLt.le j.val j.isLt.le, B.constr_basis, B.constr_basis]
              simp [v, hi, hj]
        have hx : x ∈ Submodule.span ℤ (Set.range bS) := hspan_S Submodule.mem_top
        have hy : y ∈ Submodule.span ℤ (Set.range bS) := hspan_S Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem _ hz =>
          obtain ⟨i, rfl⟩ := hz
          induction hy using Submodule.span_induction with
          | mem _ hw => obtain ⟨j, rfl⟩ := hw; exact hbasis i j
          | zero => simp
          | add _ _ _ _ a b => rw [mul_add, map_add, map_add, a, b, mul_add]
          | smul _ _ _ a => rw [mul_smul_comm, map_zsmul, map_zsmul, a, mul_smul_comm]
        | zero => simp
        | add _ _ _ _ a b => rw [add_mul, map_add, map_add, a, b, add_mul]
        | smul _ _ _ a => rw [smul_mul_assoc, map_zsmul, map_zsmul, a, smul_mul_assoc] }
  let D := (nakagawaD Q hdiscr).1; have hD_ne : (D : ZMod q) ≠ 0 := (nakagawaD Q hdiscr).2.1
  let liftD : 𝓞 K → S := fun x ↦ ⟨D • (x : K), (nakagawaD Q hdiscr).2.2 x⟩
  let φ : 𝓞 K →+* ZMod q :=
    { toFun := fun x ↦ (D : ZMod q)⁻¹ * ψ₀ (liftD x)
      map_one' := by rw [show liftD 1 = D • (1 : S) from Subtype.ext (by
        simp [liftD, zsmul_eq_mul]), map_zsmul, ψ₀.map_one, zsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hD_ne]
      map_zero' := by
        rw [show liftD 0 = 0 from Subtype.ext (by simp [liftD]), ψ₀.map_zero, mul_zero]
      map_add' := fun x y ↦ by rw [show liftD (x + y) = liftD x + liftD y from
        Subtype.ext (by simp [liftD, smul_add]), ψ₀.map_add, mul_add]
      map_mul' := fun x y ↦ by
        have h1 := congrArg ψ₀ (Subtype.ext (by simp [liftD, zsmul_eq_mul]; ring) :
          D • liftD (x * y) = liftD x * liftD y)
        rw [map_zsmul, ψ₀.map_mul, zsmul_eq_mul] at h1
        calc (D : ZMod q)⁻¹ * ψ₀ (liftD (x * y))
            = (D : ZMod q)⁻¹ * ((D : ZMod q)⁻¹ * ((D : ZMod q) * ψ₀ (liftD (x * y)))) := by
                rw [inv_mul_cancel_left₀ hD_ne]
          _ = ((D : ZMod q)⁻¹ * ψ₀ (liftD x)) * ((D : ZMod q)⁻¹ * ψ₀ (liftD y)) := by
                rw [h1]; ring }
  refine ⟨φ, fun k hk ↦ ?_⟩
  rw [show φ (nakagawaInt Q hk) = (D : ZMod q)⁻¹ * ψ₀ (liftD (nakagawaInt Q hk)) from rfl,
    show liftD (nakagawaInt Q hk) = D • sElem k hk from Subtype.ext rfl, map_zsmul]
  change (D : ZMod q)⁻¹ * (D • f₀ (sElem k hk)) = _
  rw [hf₀_elem k hk, zsmul_eq_mul, inv_mul_cancel_left₀ hD_ne]

private noncomputable def ringHomAdjoinRootEquivRoots (Q : ℤ[X])
    [hQ : Fact (Irreducible (Q.map (Int.castRingHom ℚ)))] {q : ℕ} (hq : Nat.Prime q)
    (hlc : ¬ (q : ℤ) ∣ Q.leadingCoeff) (hdiscr : ¬ (q : ℤ) ∣ Polynomial.discr Q) :
    (𝓞 (AdjoinRoot (Q.map (Int.castRingHom ℚ))) →+* ZMod q) ≃
      {a : ZMod q // (Q.map (Int.castRingHom (ZMod q))).eval a = 0} := by
  have : Fact q.Prime := ⟨hq⟩; have hdeg := natDegree_pos_of_irreducible_map_rat hQ.out
  set m : ℕ := Q.natDegree; set K := AdjoinRoot (Q.map (Int.castRingHom ℚ))
  have hlc_ne : (Q.leadingCoeff : ZMod q) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hβ_succ : ∀ k (hk : k + 1 ≤ m), (Q.leadingCoeff : ℤ) • nakagawaInt Q hk =
      (nakagawaInt Q hdeg - (Q.coeff (m - 1) : 𝓞 K)) * nakagawaInt Q (by omega : k ≤ m) +
        (Q.leadingCoeff : ℤ) • (Q.coeff (m - (k + 1)) : 𝓞 K) := fun k hk ↦
    NumberField.RingOfIntegers.ext (by
      change (Q.leadingCoeff : ℤ) • nakagawaElem Q (k + 1) = (nakagawaElem Q 1 -
        ((Q.coeff (m - 1) : ℤ) : K)) * nakagawaElem Q k +
        (Q.leadingCoeff : ℤ) • ((Q.coeff (m - (k + 1)) : ℤ) : K)
      simp only [zsmul_eq_mul, nakagawaElem, m]
      rw [hornerSeq_succ, hornerSeq_succ, hornerSeq_zero]; ring)
  let aOf : (𝓞 K →+* ZMod q) → ZMod q := fun φ ↦
    (Q.leadingCoeff : ZMod q)⁻¹ * (φ (nakagawaInt Q hdeg) - (Q.coeff (m - 1) : ZMod q))
  have hφ_β : ∀ (φ : 𝓞 K →+* ZMod q) k (hk : k ≤ m),
      φ (nakagawaInt Q hk) = hornerSeq Q (aOf φ) k := fun φ k ↦ by
    induction k with
    | zero => intro _; rw [hornerSeq_zero, show nakagawaInt Q (Nat.zero_le m) =
        (Q.leadingCoeff : 𝓞 K) from NumberField.RingOfIntegers.ext (by
          change nakagawaElem Q 0 = ((Q.leadingCoeff : ℤ) : K)
          rw [nakagawaElem, hornerSeq_zero]), map_intCast]
    | succ k ih =>
      intro hk; rw [hornerSeq_succ]; have hid := congrArg φ (hβ_succ k hk)
      simp only [zsmul_eq_mul, map_add, map_mul, map_sub, map_intCast] at hid
      rw [← mul_inv_cancel_left₀ hlc_ne (φ (nakagawaInt Q hdeg) - (Q.coeff (m - 1) : ZMod q)),
        ih (by omega)] at hid
      exact mul_left_cancel₀ hlc_ne (by linear_combination hid)
  have haOf_root : ∀ φ, (Q.map (Int.castRingHom (ZMod q))).eval (aOf φ) = 0 := fun φ ↦ by
    rw [← hornerSeq_natDegree, ← hφ_β φ m le_rfl,
      show nakagawaInt Q le_rfl = 0 from Subtype.ext (nakagawaElem_natDegree Q), map_zero]
  let φOf : {a : ZMod q // (Q.map (Int.castRingHom (ZMod q))).eval a = 0} →
      (𝓞 K →+* ZMod q) := fun ⟨a, ha⟩ ↦ (nakagawaRingHomOfRoot Q hq hdiscr a ha).1
  refine ⟨fun φ ↦ ⟨aOf φ, haOf_root φ⟩, φOf, fun φ ↦ ?_, fun ⟨a, ha⟩ ↦ Subtype.ext ?_⟩
  · ext x; obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      ((nakagawaD Q hdiscr).2.2 x)
    let b₀ : Fin m → 𝓞 K := fun i ↦ ⟨nakagawaVec Q i,
      nakagawaSubalgebra_isIntegral Q hQ.out (Submodule.subset_span ⟨i, rfl⟩)⟩
    have hx_sum : (nakagawaD Q hdiscr).1 • x = ∑ i : Fin m, c i • b₀ i :=
      NumberField.RingOfIntegers.ext (by
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_zsmul, map_sum]
        simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap]; exact hc.symm)
    have hagree : ∀ i : Fin m, φOf ⟨aOf φ, haOf_root φ⟩ (b₀ i) = φ (b₀ i) := fun i ↦ by
      by_cases hi : i.val = 0
      · rw [show b₀ i = 1 from NumberField.RingOfIntegers.ext (by
          change nakagawaVec Q i = (1 : K); simp [nakagawaVec, hi]), map_one, map_one]
      · rw [show b₀ i = nakagawaInt Q i.isLt.le from Subtype.ext (by
          simp [b₀, nakagawaInt, nakagawaVec, hi]), hφ_β φ i.val i.isLt.le]
        exact (nakagawaRingHomOfRoot Q hq hdiscr (aOf φ) (haOf_root φ)).2 i.val i.isLt.le
    have hid := congrArg φ hx_sum; have hid' := congrArg (φOf ⟨aOf φ, haOf_root φ⟩) hx_sum
    simp only [map_sum, map_mul, map_intCast, zsmul_eq_mul] at hid hid'
    simp_rw [hagree] at hid'
    exact mul_left_cancel₀ (nakagawaD Q hdiscr).2.1 (hid'.trans hid.symm)
  · change (Q.leadingCoeff : ZMod q)⁻¹ * ((nakagawaRingHomOfRoot Q hq hdiscr a ha).1
      (nakagawaInt Q hdeg) - (Q.coeff (m - 1) : ZMod q)) = a
    rw [(nakagawaRingHomOfRoot Q hq hdiscr a ha).2 1 hdeg, hornerSeq_succ, hornerSeq_zero]
    dsimp only [m]; rw [add_sub_cancel_right, mul_comm a, inv_mul_cancel_left₀ hlc_ne]

private lemma resultant_deriv_eq {E : Type*} [Field E] {f : E[X]} (hdeg : 0 < f.natDegree) :
    f.leadingCoeff ^ (f.natDegree - 1 - f.derivative.natDegree) * f.resultant f.derivative =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr := by
  have h2 := Polynomial.resultant_add_right_deg f f.derivative f.natDegree f.derivative.natDegree
    (f.natDegree - 1 - f.derivative.natDegree) le_rfl
  rw [Nat.add_sub_cancel' (Polynomial.natDegree_derivative_le (p := f))] at h2
  exact h2.symm.trans (Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg))

private lemma isCoprime_deriv_of_discr_ne_zero {E : Type*} [Field E] {f : E[X]}
    (hdeg : 0 < f.natDegree) (hd : f.discr ≠ 0) : IsCoprime f f.derivative := by
  have hf0 : f ≠ 0 := fun h ↦ by
    rw [h, Polynomial.natDegree_zero] at hdeg; exact Nat.lt_irrefl 0 hdeg
  have hres : f.resultant f.derivative ≠ 0 := fun hr0 ↦ by
    have h2 := resultant_deriv_eq hdeg; rw [hr0, mul_zero] at h2
    exact absurd h2.symm (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Polynomial.leadingCoeff_ne_zero.mpr hf0)) hd)
  exact not_not.mp ((not_and.mp (mt Polynomial.resultant_eq_zero_iff.mpr hres)) (Or.inl hf0))

private lemma discr_ne_zero_of_isCoprime_deriv {E : Type*} [Field E] {f : E[X]}
    (hdeg : 0 < f.natDegree) (hcop : IsCoprime f f.derivative) : f.discr ≠ 0 := fun hd0 ↦ by
  have hf0 : f ≠ 0 := fun h ↦ by
    rw [h, Polynomial.natDegree_zero] at hdeg; exact Nat.lt_irrefl 0 hdeg
  have h2 := resultant_deriv_eq hdeg; rw [hd0, mul_zero] at h2
  exact Polynomial.resultant_ne_zero _ _ hcop (eq_zero_of_ne_zero_of_mul_left_eq_zero
    (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf0)) h2)

/-- **Repaired Lemma `lm:A-B`:** if `P ≠ 0`, `q` is prime, `¬ (q : ℤ) ∣ P.leadingCoeff`, and
`¬ (q : ℤ) ∣ Polynomial.discr (squarefreeRadical P)`, then
`B_P(q) = ∑_{Q ∈ distinctIrredFactors P} #{v | absNorm v = q}`. -/
theorem rootsModCount_eq_sum_natCard_heightOneSpectrum {P : ℤ[X]} (hP : P ≠ 0) {q : ℕ}
    (hq : Nat.Prime q) (hlc : ¬ (q : ℤ) ∣ P.leadingCoeff)
    (hdiscr : ¬ (q : ℤ) ∣ Polynomial.discr (squarefreeRadical P)) :
    rootsModCount P q =
      ∑ Q ∈ (distinctIrredFactors P).attach,
        have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
          ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
        Nat.card {v : IsDedekindDomain.HeightOneSpectrum
          (𝓞 (AdjoinRoot (Q.1.map (Int.castRingHom ℚ)))) | Ideal.absNorm v.asIdeal = q} := by
  have : Fact q.Prime := ⟨hq⟩; have : NeZero q := ⟨hq.ne_zero⟩
  let φ := Int.castRingHom (ZMod q)
  by_cases hPdeg : P.natDegree = 0
  · have hset : distinctIrredFactors P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦
      by have := natDegree_pos_of_mem_distinctIrredFactors hQ
         have := Polynomial.natDegree_le_of_dvd (mem_distinctIrredFactors_spec hQ).2.2.2 hP; omega
    rw [show (distinctIrredFactors P).attach = ∅ from Finset.card_eq_zero.mp (by
        rw [Finset.card_attach, Finset.card_eq_zero.mpr hset]), Finset.sum_empty,
      rootsModCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hPdeg
    rw [Polynomial.leadingCoeff_C] at hlc
    exact fun a _ h0 ↦ hlc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp (by simpa using h0))
  · have hPpos : 0 < P.natDegree := Nat.pos_of_ne_zero hPdeg
    let R := squarefreeRadical P; let Rq := R.map φ
    have hR_lc : ¬ (q : ℤ) ∣ R.leadingCoeff :=
      fun h ↦ hlc (h.trans (leadingCoeff_squarefreeRadical_dvd hP))
    have hR_pos : 0 < R.natDegree := by
      rw [← sum_natDegree_distinctIrredFactors P]
      obtain ⟨Q, hQ⟩ := Finset.card_pos.mp (one_le_card_distinctIrredFactors hPpos)
      exact (natDegree_pos_of_mem_distinctIrredFactors hQ).trans_le
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hQ)
    have hRq_lc : φ R.leadingCoeff ≠ 0 :=
      fun h ↦ hR_lc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h)
    have hRq_cop : IsCoprime Rq Rq.derivative := isCoprime_deriv_of_discr_ne_zero
      ((Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hRq_lc) ▸ hR_pos) (by
        rw [discr_map_of_leadingCoeff_ne_zero φ hR_pos hRq_lc]
        exact fun h ↦ hdiscr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h))
    have hQ_info : ∀ Q ∈ distinctIrredFactors P,
        ¬ (q : ℤ) ∣ Q.leadingCoeff ∧ ¬ (q : ℤ) ∣ Q.discr := fun Q hQ ↦ by
      have hQlc : ¬ (q : ℤ) ∣ Q.leadingCoeff := fun h ↦
        hR_lc (h.trans (Polynomial.leadingCoeff_dvd_leadingCoeff (Finset.dvd_prod_of_mem _ hQ)))
      have hQq_lc : φ Q.leadingCoeff ≠ 0 :=
        fun h ↦ hQlc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h)
      let rest := ∏ Q' ∈ (distinctIrredFactors P).erase Q, Q'.map φ
      have hR_fac : Rq = Q.map φ * rest := by
        simp only [Rq, R, squarefreeRadical_def, Polynomial.map_prod]
        exact (Finset.mul_prod_erase _ _ hQ).symm
      obtain ⟨a, b, hab⟩ := hRq_cop
      have hQq_discr := discr_ne_zero_of_isCoprime_deriv
        ((Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hQq_lc) ▸
          natDegree_pos_of_mem_distinctIrredFactors hQ)
        ⟨a * rest + b * rest.derivative, b * rest, by
          rw [hR_fac, Polynomial.derivative_mul] at hab; linear_combination hab⟩
      rw [discr_map_of_leadingCoeff_ne_zero φ (natDegree_pos_of_mem_distinctIrredFactors hQ)
        hQq_lc] at hQq_discr
      exact ⟨hQlc, fun h ↦ hQq_discr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h)⟩
    have hdisj : (distinctIrredFactors P : Set ℤ[X]).PairwiseDisjoint fun Q ↦
        Finset.univ.filter fun a : ZMod q ↦ (Q.map φ).eval a = 0 := fun Q₁ hQ₁ Q₂ hQ₂ hne ↦
      Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        obtain ⟨u, v, huv⟩ := hRq_cop; have huv_eval := congrArg (Polynomial.eval a) huv
        rw [show Rq = Q₁.map φ * (Q₂.map φ *
            ∏ Q' ∈ ((distinctIrredFactors P).erase Q₁).erase Q₂, Q'.map φ) by
          simp only [Rq, R, squarefreeRadical_def, Polynomial.map_prod]
          rw [← Finset.mul_prod_erase _ _ hQ₁,
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hQ₂⟩)],
          Polynomial.derivative_mul] at huv_eval
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, ha₁, ha₂,
          zero_mul, mul_zero, add_zero] at huv_eval
        exact one_ne_zero huv_eval.symm
    have hroot_iff : ∀ a : ZMod q, (P.map φ).eval a = 0 ↔
        ∃ Q ∈ distinctIrredFactors P, (Q.map φ).eval a = 0 := fun a ↦ ⟨fun ha ↦ by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hP
      have hu_map : (((UniqueFactorizationMonoid.normalizedFactors P).map
          (Polynomial.map φ)).prod * (u : ℤ[X]).map φ).eval a = 0 := by
        rw [← Polynomial.map_multiset_prod, ← Polynomial.map_mul, hu, ha]
      rw [Polynomial.eval_mul] at hu_map
      rcases mul_eq_zero.mp hu_map with hprod0 | hu0
      · rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
        simp only [Multiset.mem_map] at hprod0; obtain ⟨_, ⟨Q, hQnf, rfl⟩, hg⟩ := hprod0
        refine ⟨Q, distinctIrredFactors_def P ▸ Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr hQnf, Nat.pos_of_ne_zero fun hQ0 ↦ ?_⟩, hg⟩
        obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hQ0
        have hc_dvd := Polynomial.leadingCoeff_dvd_leadingCoeff
          (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQnf)
        rw [Polynomial.leadingCoeff_C] at hc_dvd
        exact hlc (((ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp (by simpa using hg)).trans hc_dvd)
      · obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
        rw [← hc_eq, Polynomial.map_C, Polynomial.eval_C] at hu0
        rcases Int.isUnit_iff.mp hc_unit with rfl | rfl <;> simp at hu0,
      fun ⟨Q, hQ, hQa⟩ ↦ by
        obtain ⟨S, hPS⟩ := (mem_distinctIrredFactors_spec hQ).2.2.2
        rw [hPS, Polynomial.map_mul, Polynomial.eval_mul, hQa, zero_mul]⟩
    rw [rootsModCount_def, show (Finset.univ.filter fun a : ZMod q ↦ (P.map φ).eval a = 0) =
        (distinctIrredFactors P).biUnion
          (fun Q ↦ Finset.univ.filter fun a : ZMod q ↦ (Q.map φ).eval a = 0) by
      ext a; simp [hroot_iff], Finset.card_biUnion hdisj, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
      ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
    obtain ⟨hQlc, hQdiscr⟩ := hQ_info Q.1 Q.2
    rw [natCard_heightOneSpectrum_absNorm_eq _ hq,
      Nat.card_congr (ringHomAdjoinRootEquivRoots Q.1 hq hQlc hQdiscr),
      Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Errata disproof (`lm:A-B`):** without `¬ (q : ℤ) ∣ P.leadingCoeff`, the identity
`B_P(q) = ∑_{Q} A_{K_Q}(q)` fails even when `¬ (q : ℤ) ∣ Δ(\widetilde{P})`: at
`P = 2 * X + 1` and `q = 2`, `¬ (2 : ℤ) ∣ Δ(\widetilde{P}) = 1` yet `B_P(2) = 0 ≠ 1`. -/
theorem not_lm_A_B_without_not_dvd_leadingCoeff :
    ∃ (P : ℤ[X]) (q : ℕ), P ≠ 0 ∧ Nat.Prime q ∧
      ¬ (q : ℤ) ∣ Polynomial.discr (squarefreeRadical P) ∧
      rootsModCount P q ≠
        ∑ Q ∈ (distinctIrredFactors P).attach,
          have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
            ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
          Nat.card {v : IsDedekindDomain.HeightOneSpectrum
            (𝓞 (AdjoinRoot (Q.1.map (Int.castRingHom ℚ)))) | Ideal.absNorm v.asIdeal = q} := by
  let P : ℤ[X] := Polynomial.C 2 * Polynomial.X + 1
  have hP : P ≠ 0 := fun h ↦ by
    have := congrArg (fun f : ℤ[X] ↦ f.eval 0) h; norm_num [P] at this
  have hPdeg : P.natDegree = 1 := by
    rw [show P = Polynomial.C 2 * Polynomial.X + Polynomial.C 1 by rfl,
      Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
  have hcard1 : (distinctIrredFactors P).card = 1 := le_antisymm
    (hPdeg ▸ card_distinctIrredFactors_le_natDegree hP)
    (one_le_card_distinctIrredFactors (by omega))
  obtain ⟨Q, hQ_eq⟩ := Finset.card_eq_one.mp hcard1
  have hQ_mem : Q ∈ distinctIrredFactors P := by rw [hQ_eq]; simp
  have hQ_deg : Q.natDegree = 1 := by
    have := natDegree_pos_of_mem_distinctIrredFactors hQ_mem
    have := Polynomial.natDegree_le_of_dvd (mem_distinctIrredFactors_spec hQ_mem).2.2.2 hP; omega
  refine ⟨P, 2, hP, Nat.prime_two, ?_, ?_⟩
  · rw [squarefreeRadical_def, hQ_eq, Finset.prod_singleton, Polynomial.discr_of_degree_eq_one
      (Polynomial.degree_eq_iff_natDegree_eq
        (irreducible_of_mem_distinctIrredFactors hQ_mem).ne_zero |>.mpr hQ_deg)]; norm_num
  · have hLHS : rootsModCount P 2 = 0 := by
      rw [rootsModCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _; simp [P, show (2 : ZMod 2) = 0 by decide]
    obtain ⟨Q', hQ'_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_attach, hcard1] : (distinctIrredFactors P).attach.card = 1)
    have hQ'_deg : Q'.1.natDegree = 1 := (by simpa [hQ_eq] using Q'.2 : Q'.1 = Q) ▸ hQ_deg
    have : Fact (Irreducible (Q'.1.map (Int.castRingHom ℚ))) :=
      ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q'.2⟩
    let K := AdjoinRoot (Q'.1.map (Int.castRingHom ℚ))
    have hℚ_surj : Function.Surjective (algebraMap ℚ K) := fun x ↦
      LinearMap.mem_range.mp ((Submodule.eq_top_of_finrank_eq
        ((LinearEquiv.ofInjective (Algebra.linearMap ℚ K) (algebraMap ℚ K).injective).finrank_eq
          |>.symm.trans (by rw [Module.finrank_self, finrank_adjoinRoot Q'.1, hQ'_deg]))) ▸
        Submodule.mem_top)
    let eOK : ℤ ≃+* 𝓞 K := RingEquiv.ofBijective (algebraMap ℤ (𝓞 K))
      ⟨fun a b hab ↦ FaithfulSMul.algebraMap_injective ℤ K (by
          simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap (𝓞 K) K) hab),
       fun x ↦ by
        obtain ⟨r, hr⟩ := hℚ_surj (x : K)
        obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
          ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := K)).mp (by rw [hr]; exact x.2))
        exact ⟨n, Subtype.ext (by
          change algebraMap ℤ K n = (x : K)
          simp only [IsScalarTower.algebraMap_apply ℤ ℚ K, hn, hr])⟩⟩
    have hcard_hom : Nat.card (𝓞 K →+* ZMod 2) = 1 := by
      rw [Nat.card_congr ⟨fun f ↦ f.comp eOK.toRingHom, fun g ↦ g.comp eOK.symm.toRingHom,
        fun f ↦ by ext x; exact congrArg f (eOK.apply_symm_apply x),
        fun g ↦ by ext n; exact congrArg g (eOK.symm_apply_apply n)⟩,
        Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun f g ↦ RingHom.ext_int f g⟩, ⟨Int.castRingHom (ZMod 2)⟩⟩
    rw [hLHS, hQ'_eq, Finset.sum_singleton, natCard_heightOneSpectrum_absNorm_eq _ Nat.prime_two,
      hcard_hom]; norm_num

end PrimeCounting

end Papers.arxiv_2511_04240
