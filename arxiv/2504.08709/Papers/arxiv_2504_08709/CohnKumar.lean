module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Leite, António Machiavelo, "On
   the Cycle Structure of the Metacommutation Map", arXiv:2504.08709 (v1),
   https://arxiv.org/abs/2504.08709v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08709.ProjectiveSplit
public import Papers.arxiv_2504_08709.ProjectiveInert
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Theorem 1 (Cohn–Kumar) and Uniform Cycle Length of Metacommutation

This module proves Cohn–Kumar Theorem 1 (`\label{thm1}` in Section 1 of the source paper) and
the uniform non-trivial cycle length theorem for `metacommutationPerm` (`τ_{ξ,p}`) on
`HurwitzPrimeClass p` (`Π_p`), bridging `τ_{ξ,p}` to roots of `charQuadPoly p q ξ` (`f_{ξ,p}`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_08709.sign_metacommutationPerm`:
  `(metacommutationPerm hp hq hpq ξ hξ).sign = legendreSym p q` for all distinct primes `p ≠ q`.
* `Papers.arxiv_2504_08709.metacommutationPerm_eq_one_iff`:
  `metacommutationPerm hp hq hpq ξ hξ = 1 ↔ p = 2 ∨ CongruentToIntMod p ξ`.
* `Papers.arxiv_2504_08709.card_fixedPoints_metacommutationPerm`:
  fixed-point count `1 + legendreSym p (tr ξ ^ 2 - 4 * q)` for odd `p ≠ q` and non-congruent `ξ`.
* `Papers.arxiv_2504_08709.nonTrivialCycleLength`:
  the common length `ℓ_{ξ,p} = orderOf (metacommutationPerm ...)` of non-trivial cycles when
  `p ≠ 2` and `¬ CongruentToIntMod p ξ`.
* `Papers.arxiv_2504_08709.cycleType_metacommutationPerm_eq_replicate`:
  uniform cycle-type decomposition and divisibility `ℓ ∣ p + 1`, `ℓ = p`, or `ℓ ∣ p - 1`.
* `Papers.arxiv_2504_08709.isPrimitiveRoot_of_isRoot_charQuadPoly`:
  in any field extension `L` of `ZMod p`, every root `μ` of `charQuadPoly p q ξ` satisfies `μ = 1`
  when `ℓ = p` and `IsPrimitiveRoot μ ℓ` when `ℓ ≠ p`.

## Source correspondence

* Section 1 (`MetaCycleStructure_08042025.tex`, lines 153–267): Theorem 1, uniform
  cycle length `ℓ_{ξ,p}`, divisibility into `p + 1, p, p - 1`, and connection to roots of
  `f_{ξ,p}`.

## Formalization Notes

None.
-/

public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2504_08709

private lemma zmod_prime_ne_zero_ck {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h
  exact hpq ((Nat.dvd_prime hq).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private lemma quatToMat2_trace_sq_sub_four_det {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) :
    let N := (quatToMat2 hp2 huv (modPRingHom p hp2 ξ))ᵀ
    N.trace ^ 2 - 4 * N.det = (((tr ξ) ^ 2 - 4 * (q : ℤ) : ℤ) : ZMod p) := by
  intro N
  have htr : N.trace = (tr ξ : ZMod p) := by
    rw [Matrix.trace_transpose, trace_quatToMat2, two_mul_re_modPRingHom]
  have hdet : N.det = (q : ZMod p) := by
    rw [Matrix.det_transpose, det_quatToMat2, normSq_modPRingHom, hξ, Int.cast_natCast]
  rw [htr, hdet]
  push_cast
  ring

private lemma mat2_transpose_isScalar_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u v : ZMod p} (huv : u ^ 2 + v ^ 2 = -1) (ξ : HurwitzQuaternion) :
    (∃ c : ZMod p, (quatToMat2 hp2 huv (modPRingHom p hp2 ξ))ᵀ =
        c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ↔
      CongruentToIntMod p ξ := by
  rw [congruentToIntMod_iff_modPRingHom_im p hp2, ← quatToMat2_isScalar_iff hp2 huv]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have ht := congrArg Matrix.transpose hc
    simpa [Matrix.transpose_smul, Matrix.transpose_one] using ht
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have ht := congrArg Matrix.transpose hc
    simpa [Matrix.transpose_smul, Matrix.transpose_one] using ht

private lemma metacommutationPerm_eq_one_of_two {q : ℕ} (hq : q.Prime) (hpq : 2 ≠ q)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) :
    metacommutationPerm Nat.prime_two hq hpq ξ hξ = 1 := by
  have hsub : Subsingleton (HurwitzPrimeClass 2) := by
    rw [← Fintype.card_le_one_iff_subsingleton, card_hurwitzPrimeClass_two]
  exact Subsingleton.elim _ _

private lemma legendreSym_two_odd_prime {q : ℕ} (hq : q.Prime) (hq2 : 2 ≠ q) :
    legendreSym 2 q = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq_odd : (q : ZMod 2) ≠ 0 := by
    intro h0
    have hdvd : 2 ∣ q := (ZMod.natCast_eq_zero_iff q 2).mp h0
    exact hq2 ((Nat.dvd_prime hq).mp hdvd |>.resolve_left Nat.prime_two.ne_one)
  rw [legendreSym.eq_one_iff']
  · refine ⟨1, ?_⟩
    generalize (q : ZMod 2) = z at hq_odd ⊢
    fin_cases z
    · exact absurd rfl hq_odd
    · rfl
  · exact hq_odd

private theorem metacommutationPerm_odd_cases {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) :
    ((Equiv.Perm.sign (metacommutationPerm Fact.out hq hpq ξ hξ) : ℤ) = legendreSym p q) ∧
    (metacommutationPerm Fact.out hq hpq ξ hξ = 1 ↔ CongruentToIntMod p ξ) ∧
    (¬ CongruentToIntMod p ξ →
      ((Finset.univ.filter fun c ↦
          metacommutationPerm Fact.out hq hpq ξ hξ c = c).card : ℤ) =
        1 + legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ))) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨u, v, huv⟩ := exists_sq_add_sq_eq_neg_one p
  let e := hurwitzPrimeClassEquivProj1 hp2 huv
  let _ : Fintype (Projectivization (ZMod p) (Fin 2 → ZMod p)) :=
    Fintype.ofEquiv (HurwitzPrimeClass p) e
  let M := quatToMat2 hp2 huv (modPRingHom p hp2 ξ)
  let N := Mᵀ
  have hq0 : (q : ZMod p) ≠ 0 := zmod_prime_ne_zero_ck hq hpq
  have hN_det_eq : N.det = (q : ZMod p) := by
    simp only [N, M, Matrix.det_transpose, det_quatToMat2, normSq_modPRingHom, hξ, Int.cast_natCast]
  have hN_det : N.det ≠ 0 := by rw [hN_det_eq]; exact hq0
  have hN_disc : N.trace ^ 2 - 4 * N.det = (((tr ξ) ^ 2 - 4 * (q : ℤ) : ℤ) : ZMod p) :=
    quatToMat2_trace_sq_sub_four_det hp2 huv ξ hξ
  have hconj : e.permCongr (metacommutationPerm hp hq hpq ξ hξ) = proj2Perm N hN_det := by
    apply Equiv.ext
    intro x
    rw [Equiv.permCongr_apply]
    have hx := hurwitzPrimeClassEquivProj1_metacommutationPerm hp2 hq hpq huv ξ hξ hN_det (e.symm x)
    rw [e.apply_symm_apply] at hx
    exact hx
  have hsign_eq : Equiv.Perm.sign (metacommutationPerm hp hq hpq ξ hξ) =
      Equiv.Perm.sign (proj2Perm N hN_det) := by
    rw [← Equiv.Perm.sign_permCongr e, hconj]
  have hfix_eq : (Finset.univ.filter fun c ↦ metacommutationPerm hp hq hpq ξ hξ c = c).card =
      (Finset.univ.filter fun x ↦ proj2Perm N hN_det x = x).card := by
    have h1 := card_fixedPoints_permCongr e (metacommutationPerm hp hq hpq ξ hξ)
    rw [hconj] at h1
    exact h1.symm
  have hid_iff : metacommutationPerm hp hq hpq ξ hξ = 1 ↔ CongruentToIntMod p ξ := by
    have hperm_one : metacommutationPerm hp hq hpq ξ hξ = 1 ↔ proj2Perm N hN_det = 1 := by
      rw [← hconj]
      constructor
      · intro h1; rw [h1]; ext x; simp
      · intro h1
        apply e.permCongr.injective
        rw [h1]; ext x; simp
    exact hperm_one.trans
      ((proj2Perm_eq_one_iff N hN_det).trans (mat2_transpose_isScalar_iff hp2 huv ξ))
  have hq_sq : (IsSquare (q : ZMod p) ↔ legendreSym p q = 1) :=
    (legendreSym.eq_one_iff' p hq0).symm
  have hsign_from_sq : ((Equiv.Perm.sign (proj2Perm N hN_det) : ℤ) = 1 ↔ IsSquare N.det) →
      (Equiv.Perm.sign (metacommutationPerm hp hq hpq ξ hξ) : ℤ) = legendreSym p q := by
    intro hiff
    rw [hsign_eq]
    rw [hN_det_eq] at hiff
    rcases legendreSym.eq_one_or_neg_one p (a := (q : ℤ)) (by simpa using hq0) with h1 | hm1
    · rw [h1]
      have hsq : IsSquare (q : ZMod p) := hq_sq.mpr (by simpa using h1)
      exact hiff.mpr hsq
    · rw [hm1]
      have hnsq : ¬ IsSquare (q : ZMod p) := fun hsq ↦ by
        have := hq_sq.mp hsq; omega
      have hne1 : (Equiv.Perm.sign (proj2Perm N hN_det) : ℤ) ≠ 1 := fun h1' ↦
        hnsq (hiff.mp h1')
      rcases Int.units_eq_one_or (Equiv.Perm.sign (proj2Perm N hN_det)) with h1' | hm1'
      · exfalso; exact hne1 (congrArg Units.val h1')
      · exact congrArg Units.val hm1'
  by_cases hcong : CongruentToIntMod p ξ
  · have hperm1 : metacommutationPerm hp hq hpq ξ hξ = 1 := hid_iff.mpr hcong
    have hq_is_sq : IsSquare (q : ZMod p) := by
      obtain ⟨hi, hj, hk⟩ := (congruentToIntMod_iff_modPRingHom_im p hp2 ξ).mp hcong
      refine ⟨(modPRingHom p hp2 ξ).re, ?_⟩
      have hn := normSq_modPRingHom p hp2 ξ
      rw [Quaternion.normSq_def', hi, hj, hk, hξ, Int.cast_natCast] at hn
      linear_combination hn.symm
    have hsign_leg : (Equiv.Perm.sign (metacommutationPerm hp hq hpq ξ hξ) : ℤ) =
        legendreSym p q := by
      rw [hperm1, map_one, Units.val_one]
      exact (hq_sq.mp hq_is_sq).symm
    exact ⟨hsign_leg, hid_iff, fun hnc ↦ absurd hcong hnc⟩
  · have hns : ¬ ∃ c : ZMod p, N = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := fun hc ↦
      hcong ((mat2_transpose_isScalar_iff hp2 huv ξ).mp hc)
    by_cases hsq_disc : IsSquare (N.trace ^ 2 - 4 * N.det)
    · obtain ⟨s, hs⟩ := hsq_disc
      have hs' : s ^ 2 = N.trace ^ 2 - 4 * N.det := by rw [sq, hs]
      by_cases hs0 : s = 0
      · have hdisc0 : N.trace ^ 2 - 4 * N.det = 0 := by rw [← hs', hs0, zero_pow two_ne_zero]
        obtain ⟨hfix, _, hsign, hdet_sq⟩ := proj2Perm_disc_zero hp2 N hN_det hns hdisc0
        have hsign_leg : (Equiv.Perm.sign (metacommutationPerm hp hq hpq ξ hξ) : ℤ) =
            legendreSym p q := by
          rw [hsign_eq, hsign, Units.val_one]
          rw [hN_det_eq] at hdet_sq
          exact (hq_sq.mp hdet_sq).symm
        refine ⟨hsign_leg, hid_iff, fun _ ↦ ?_⟩
        have hleg0 : legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = 0 := by
          rw [legendreSym.eq_zero_iff, ← hN_disc, hdisc0]
        rw [hfix_eq, hfix, hleg0]; norm_num
      · obtain ⟨hfix, _, _, _, _, hsign_iff, _⟩ := proj2Perm_disc_sq.{0} hp2 N hN_det hs0 hs'
        refine ⟨hsign_from_sq hsign_iff, hid_iff, fun _ ↦ ?_⟩
        have hdisc_ne : ((tr ξ ^ 2 - 4 * (q : ℤ) : ℤ) : ZMod p) ≠ 0 := by
          rw [← hN_disc, ← hs']
          exact pow_ne_zero 2 hs0
        have hleg1 : legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = 1 := by
          rw [legendreSym.eq_one_iff p hdisc_ne, ← hN_disc]
          exact ⟨s, hs⟩
        rw [hfix_eq, hfix, hleg1]; norm_num
    · have hdisc_all : ∀ s : ZMod p, s ^ 2 ≠ N.trace ^ 2 - 4 * N.det := fun s hs ↦
        hsq_disc ⟨s, by rw [← sq, hs]⟩
      obtain ⟨hfix, _, _, _, _, hsign_iff, _⟩ := proj2Perm_disc_nonsq.{0} hp2 N hN_det hdisc_all
      refine ⟨hsign_from_sq hsign_iff, hid_iff, fun _ ↦ ?_⟩
      have hlegm1 : legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        intro ⟨s, hs⟩
        exact hsq_disc ⟨s, by rw [hN_disc]; exact hs⟩
      rw [hfix_eq, hfix, hlegm1]; norm_num

/-- For distinct rational primes `p ≠ q` and a Hurwitz prime `ξ` of reduced norm `q`, the sign of
the metacommutation permutation `τ_{ξ,p}` equals the Legendre symbol `(q / p)`. -/
theorem sign_metacommutationPerm {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) :
    (Equiv.Perm.sign (metacommutationPerm Fact.out hq hpq ξ hξ) : ℤ) = legendreSym p q := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [metacommutationPerm_eq_one_of_two hq hpq ξ hξ, map_one, Units.val_one]
    exact (legendreSym_two_odd_prime hq hpq).symm
  · exact (metacommutationPerm_odd_cases hp2 hq hpq ξ hξ).1

/-- The metacommutation permutation `τ_{ξ,p}` is the identity if and only if `p = 2` or `ξ` is
congruent to a rational integer modulo `p`. -/
theorem metacommutationPerm_eq_one_iff {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) :
    metacommutationPerm Fact.out hq hpq ξ hξ = 1 ↔ p = 2 ∨ CongruentToIntMod p ξ := by
  by_cases hp2 : p = 2
  · subst hp2
    simp [metacommutationPerm_eq_one_of_two hq hpq ξ hξ]
  · simpa [hp2] using (metacommutationPerm_odd_cases hp2 hq hpq ξ hξ).2.1

/-- For distinct primes `p ≠ q` with `p` odd and `ξ` not congruent to a rational integer modulo `p`,
the number of fixed points of `τ_{ξ,p}` on `HurwitzPrimeClass p` equals
`1 + ((Tr(ξ)^2 - 4q) / p)`. -/
theorem card_fixedPoints_metacommutationPerm {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    ((Finset.univ.filter fun c : HurwitzPrimeClass p ↦
        metacommutationPerm Fact.out hq hpq ξ hξ c = c).card : ℤ) =
      1 + legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) :=
  (metacommutationPerm_odd_cases hp2 hq hpq ξ hξ).2.2 hnc

/-- The common length `ℓ_{ξ,p}` of all non-trivial (non-fixed-point) cycles of `τ_{ξ,p}`, defined as
`orderOf (metacommutationPerm Fact.out hq hpq ξ hξ)` when `p ≠ 2` and `¬ CongruentToIntMod p ξ`. -/
noncomputable def nonTrivialCycleLength {p q : ℕ} [Fact p.Prime] (_hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (_hnc : ¬ CongruentToIntMod p ξ) : ℕ :=
  orderOf (metacommutationPerm Fact.out hq hpq ξ hξ)

/-- Defining formula for `nonTrivialCycleLength`. -/
theorem nonTrivialCycleLength_def {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    nonTrivialCycleLength hp2 hq hpq ξ hξ hnc =
      orderOf (metacommutationPerm Fact.out hq hpq ξ hξ) := by rfl

/-- For odd `p` and `¬ CongruentToIntMod p ξ`, `τ_{ξ,p}` has non-trivial cycle length
`1 < ℓ_{ξ,p}`. -/
theorem one_lt_nonTrivialCycleLength {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    1 < nonTrivialCycleLength hp2 hq hpq ξ hξ hnc := by
  have hne1 : metacommutationPerm Fact.out hq hpq ξ hξ ≠ 1 := by
    intro h1
    rw [metacommutationPerm_eq_one_iff] at h1
    rcases h1 with rfl | h
    · exact hp2 rfl
    · exact hnc h
  have hord_pos : 0 < orderOf (metacommutationPerm Fact.out hq hpq ξ hξ) := orderOf_pos _
  have hord_ne1 : orderOf (metacommutationPerm Fact.out hq hpq ξ hξ) ≠ 1 := fun h1 ↦
    hne1 (orderOf_eq_one_iff.mp h1)
  change 1 < orderOf (metacommutationPerm Fact.out hq hpq ξ hξ)
  omega

/-- Every cycle in `(metacommutationPerm Fact.out hq hpq ξ hξ).cycleType` has length equal to
`ℓ = nonTrivialCycleLength hp2 hq hpq ξ hξ hnc`, and `ℓ` divides `p + 1`, `p`, or `p - 1`
according as `((Tr(ξ)^2 - 4q) / p)` is `-1`, `0`, or `1`. -/
theorem cycleType_metacommutationPerm_eq_replicate {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    let τ := metacommutationPerm Fact.out hq hpq ξ hξ
    let ℓ := nonTrivialCycleLength hp2 hq hpq ξ hξ hnc
    (τ.cycleType = Multiset.replicate τ.cycleType.card ℓ) ∧
    (∀ c ∈ τ.cycleType, c = ℓ) ∧
    ((ℓ = p ∧ legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = 0 ∧
        τ.cycleType = {p} ∧ (Finset.univ.filter fun x ↦ τ x = x).card = 1) ∨
     (ℓ ∣ p - 1 ∧ legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = 1 ∧
        τ.cycleType = Multiset.replicate ((p - 1) / ℓ) ℓ ∧
        (Finset.univ.filter fun x ↦ τ x = x).card = 2) ∨
     (ℓ ∣ p + 1 ∧ legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = -1 ∧
        τ.cycleType = Multiset.replicate ((p + 1) / ℓ) ℓ ∧
        (Finset.univ.filter fun x ↦ τ x = x).card = 0)) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨u, v, huv⟩ := exists_sq_add_sq_eq_neg_one p
  let e := hurwitzPrimeClassEquivProj1 hp2 huv
  let _ : Fintype (Projectivization (ZMod p) (Fin 2 → ZMod p)) :=
    Fintype.ofEquiv (HurwitzPrimeClass p) e
  let N := (quatToMat2 hp2 huv (modPRingHom p hp2 ξ))ᵀ
  have hq0 : (q : ZMod p) ≠ 0 := zmod_prime_ne_zero_ck hq hpq
  have hN_det_eq : N.det = (q : ZMod p) := by
    simp only [N, Matrix.det_transpose, det_quatToMat2, normSq_modPRingHom, hξ, Int.cast_natCast]
  have hN_det : N.det ≠ 0 := by rw [hN_det_eq]; exact hq0
  have hN_disc : N.trace ^ 2 - 4 * N.det = (((tr ξ) ^ 2 - 4 * (q : ℤ) : ℤ) : ZMod p) :=
    quatToMat2_trace_sq_sub_four_det hp2 huv ξ hξ
  have hconj : e.permCongr (metacommutationPerm hp hq hpq ξ hξ) = proj2Perm N hN_det := by
    apply Equiv.ext; intro x; rw [Equiv.permCongr_apply]
    have hx := hurwitzPrimeClassEquivProj1_metacommutationPerm hp2 hq hpq huv ξ hξ hN_det (e.symm x)
    rw [e.apply_symm_apply] at hx; exact hx
  have hct_eq :
      (metacommutationPerm hp hq hpq ξ hξ).cycleType = (proj2Perm N hN_det).cycleType := by
    rw [← cycleType_permCongr e, hconj]
  have hfix_eq : (Finset.univ.filter fun c ↦
      metacommutationPerm hp hq hpq ξ hξ c = c).card =
      (Finset.univ.filter fun x ↦ proj2Perm N hN_det x = x).card := by
    have h1 := card_fixedPoints_permCongr e (metacommutationPerm hp hq hpq ξ hξ)
    rw [hconj] at h1
    exact h1.symm
  have hns : ¬ ∃ c : ZMod p, N = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := fun hc ↦
    hnc ((mat2_transpose_isScalar_iff hp2 huv ξ).mp hc)
  have hsummary :
      (∃ m k : ℕ, 1 < m ∧
        (metacommutationPerm hp hq hpq ξ hξ).cycleType = Multiset.replicate k m) →
      ∀ c ∈ (metacommutationPerm hp hq hpq ξ hξ).cycleType,
        c = nonTrivialCycleLength hp2 hq hpq ξ hξ hnc := by
    rintro ⟨m, k, _, hrep⟩
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, Multiset.replicate_zero, Equiv.Perm.cycleType_eq_zero] at hrep
      rw [metacommutationPerm_eq_one_iff] at hrep
      rcases hrep with rfl | h
      · exact hp2 rfl
      · exact hnc h
    have hlcm : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = m := by
      change orderOf (metacommutationPerm hp hq hpq ξ hξ) = m
      rw [← Equiv.Perm.lcm_cycleType, hrep]
      have hd1 : m ∣ (Multiset.replicate k m).lcm := Multiset.dvd_lcm
        (Multiset.mem_replicate.mpr ⟨hk_ne, rfl⟩)
      have hd2 : (Multiset.replicate k m).lcm ∣ m :=
        Multiset.lcm_dvd.mpr fun c hc ↦ by
          rw [Multiset.mem_replicate] at hc; rw [hc.2]
      exact Nat.dvd_antisymm hd2 hd1
    intro c hc
    rw [hrep, Multiset.mem_replicate] at hc
    rw [hc.2, hlcm]
  by_cases hsq_disc : IsSquare (N.trace ^ 2 - 4 * N.det)
  · obtain ⟨s, hs⟩ := hsq_disc
    have hs' : s ^ 2 = N.trace ^ 2 - 4 * N.det := by rw [sq, hs]
    by_cases hs0 : s = 0
    · have hdisc0 : N.trace ^ 2 - 4 * N.det = 0 := by rw [← hs', hs0, zero_pow two_ne_zero]
      obtain ⟨hfix, hct, _, _⟩ := proj2Perm_disc_zero hp2 N hN_det hns hdisc0
      have hct_τ : (metacommutationPerm hp hq hpq ξ hξ).cycleType = {p} := hct_eq.trans hct
      have hrep : (metacommutationPerm hp hq hpq ξ hξ).cycleType = Multiset.replicate 1 p := by
        simpa using hct_τ
      have hmem := hsummary ⟨p, 1, hp.one_lt, hrep⟩
      have hℓ : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p :=
        (hmem p (by rw [hct_τ]; simp)).symm
      have hleg0 : legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = 0 := by
        rw [legendreSym.eq_zero_iff, ← hN_disc, hdisc0]
      refine ⟨Multiset.eq_replicate.mpr ⟨rfl, hmem⟩, hmem, Or.inl ⟨hℓ, hleg0, hct_τ, ?_⟩⟩
      rw [hfix_eq, hfix]
    · obtain ⟨hfix, l, hl1, hldvd, hct, _, _⟩ := proj2Perm_disc_sq.{0} hp2 N hN_det hs0 hs'
      have hct_τ : (metacommutationPerm hp hq hpq ξ hξ).cycleType =
          Multiset.replicate ((p - 1) / l) l := hct_eq.trans hct
      have hk_pos : 0 < (p - 1) / l := by
        obtain ⟨m, hm⟩ := hldvd
        have hpm1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
        rw [hm, Nat.mul_div_cancel_left _ (by omega)]
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hm; omega
      have hmem := hsummary ⟨l, (p - 1) / l, hl1, hct_τ⟩
      have hℓ : l = nonTrivialCycleLength hp2 hq hpq ξ hξ hnc :=
        hmem l (by rw [hct_τ, Multiset.mem_replicate]; exact ⟨hk_pos.ne', rfl⟩)
      have hdisc_ne : ((tr ξ ^ 2 - 4 * (q : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        rw [← hN_disc, ← hs']; exact pow_ne_zero 2 hs0
      have hleg1 : legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = 1 := by
        rw [legendreSym.eq_one_iff p hdisc_ne, ← hN_disc]; exact ⟨s, hs⟩
      refine ⟨Multiset.eq_replicate.mpr ⟨rfl, hmem⟩, hmem, Or.inr (Or.inl ⟨?_, hleg1, ?_, ?_⟩)⟩
      · rwa [← hℓ]
      · rwa [← hℓ]
      · rw [hfix_eq, hfix]
  · have hdisc_all : ∀ s : ZMod p, s ^ 2 ≠ N.trace ^ 2 - 4 * N.det := fun s hs ↦
      hsq_disc ⟨s, by rw [← sq, hs]⟩
    obtain ⟨hfix, l, hl1, hldvd, hct, _, _⟩ := proj2Perm_disc_nonsq.{0} hp2 N hN_det hdisc_all
    have hct_τ : (metacommutationPerm hp hq hpq ξ hξ).cycleType =
        Multiset.replicate ((p + 1) / l) l := hct_eq.trans hct
    have hk_pos : 0 < (p + 1) / l := by
      obtain ⟨m, hm⟩ := hldvd
      rw [hm, Nat.mul_div_cancel_left _ (by omega)]
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hm; omega
    have hmem := hsummary ⟨l, (p + 1) / l, hl1, hct_τ⟩
    have hℓ : l = nonTrivialCycleLength hp2 hq hpq ξ hξ hnc :=
      hmem l (by rw [hct_τ, Multiset.mem_replicate]; exact ⟨hk_pos.ne', rfl⟩)
    have hlegm1 : legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      intro ⟨s, hs⟩
      exact hsq_disc ⟨s, by rw [hN_disc]; exact hs⟩
    refine ⟨Multiset.eq_replicate.mpr ⟨rfl, hmem⟩, hmem, Or.inr (Or.inr ⟨?_, hlegm1, ?_, ?_⟩)⟩
    · rwa [← hℓ]
    · rwa [← hℓ]
    · rw [hfix_eq, hfix]

/-- When `p ≠ 2` and `¬ CongruentToIntMod p ξ`, `ℓ_{ξ,p} = p` if and only if
`p ∣ tr ξ ^ 2 - 4 * q` (equivalently `τ_{ξ,p}` has cycle type `{p}`). -/
theorem nonTrivialCycleLength_eq_prime_iff {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) :
    nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p ↔ (p : ℤ) ∣ tr ξ ^ 2 - 4 * (q : ℤ) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, hcases⟩ := cycleType_metacommutationPerm_eq_replicate hp2 hq hpq ξ hξ hnc
  rcases hcases with ⟨hℓ, hleg, _, _⟩ | ⟨hdvd, hleg, _, _⟩ | ⟨hdvd, hleg, _, _⟩
  · constructor
    · intro _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← legendreSym.eq_zero_iff p]
      exact hleg
    · intro _; exact hℓ
  · constructor
    · intro heq
      rw [heq] at hdvd
      exfalso
      exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
        (Nat.sub_lt hp.pos Nat.one_pos) hdvd
    · intro hdiv
      have hleg0 : legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = 0 := by
        rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdiv
      omega
  · constructor
    · intro heq
      rw [heq] at hdvd
      exfalso
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hdvd
      exact hp.not_dvd_one h1
    · intro hdiv
      have hleg0 : legendreSym p (tr ξ ^ 2 - 4 * (q : ℤ)) = 0 := by
        rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdiv
      omega

/-- Divisibility dichotomy: `ℓ_{ξ,p}` divides `p - 1` or `p + 1` whenever `ℓ_{ξ,p} ≠ p`; in
particular `¬ p ∣ ℓ_{ξ,p}` whenever `ℓ_{ξ,p} ≠ p`. -/
theorem not_dvd_nonTrivialCycleLength_of_ne {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ) (hne : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc ≠ p) :
    ¬ p ∣ nonTrivialCycleLength hp2 hq hpq ξ hξ hnc := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, hcases⟩ := cycleType_metacommutationPerm_eq_replicate hp2 hq hpq ξ hξ hnc
  rcases hcases with ⟨hℓ, _, _, _⟩ | ⟨hdvd, _, _, _⟩ | ⟨hdvd, _, _, _⟩
  · exact absurd hℓ hne
  · intro hpdvd
    have h1 := hpdvd.trans hdvd
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos Nat.one_pos) h1
  · intro hpdvd
    have h1 : p ∣ p + 1 := hpdvd.trans hdvd
    have h2 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h1
    exact hp.not_dvd_one h2

/-- When `ℓ_{ξ,p} = p`, the quadratic polynomial `charQuadPoly p q ξ` factors as `(X - 1) ^ 2`. -/
theorem charQuadPoly_eq_X_sub_one_sq_of_eq_prime {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ)
    (hℓ : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p) :
    charQuadPoly p q ξ = (X - 1) ^ 2 := by
  have hdiv : (p : ℤ) ∣ tr ξ ^ 2 - 4 * (q : ℤ) :=
    (nonTrivialCycleLength_eq_prime_iff hp2 hq hpq ξ hξ hnc).mp hℓ
  have hzmod : ((tr ξ : ℤ) : ZMod p) ^ 2 = 4 * (q : ZMod p) := by
    have h1 : ((tr ξ ^ 2 - 4 * (q : ℤ) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
    push_cast at h1
    exact sub_eq_zero.mp h1
  have hq0 : (q : ZMod p) ≠ 0 := zmod_prime_ne_zero_ck hq hpq
  have hcoeff : (2 - ((tr ξ : ℤ) : ZMod p) ^ 2 * (q : ZMod p)⁻¹ : ZMod p) = -2 := by
    rw [hzmod, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
    ring
  rw [charQuadPoly_def, hcoeff]
  simp only [map_neg, map_ofNat]
  ring

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (n : ℕ) :
    (e.permCongr σ) ^ n = e.permCongr (σ ^ n) := by
  induction n with
  | zero =>
    apply Equiv.ext; intro x; simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    apply Equiv.ext; intro x; simp

/-- For odd prime `p`, prime `q ≠ p`, `ξ.normSq = q` not congruent to an integer modulo `p`, and
any field extension `L` of `ZMod p`, every root `μ : L` of `charQuadPoly p q ξ` equals `1` if
`ℓ_{ξ,p} = p`, and is a primitive `ℓ_{ξ,p}`-th root of unity if `ℓ_{ξ,p} ≠ p`. -/
theorem isPrimitiveRoot_of_isRoot_charQuadPoly {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (hnc : ¬ CongruentToIntMod p ξ)
    (L : Type*) [Field L] [Algebra (ZMod p) L] {μ : L}
    (hμ : ((charQuadPoly p q ξ).map (algebraMap (ZMod p) L)).IsRoot μ) :
    (nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p → μ = 1) ∧
    (nonTrivialCycleLength hp2 hq hpq ξ hξ hnc ≠ p →
      IsPrimitiveRoot μ (nonTrivialCycleLength hp2 hq hpq ξ hξ hnc)) := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hℓ : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = p
  · refine ⟨fun _ ↦ ?_, fun hne ↦ absurd hℓ hne⟩
    rw [charQuadPoly_eq_X_sub_one_sq_of_eq_prime hp2 hq hpq ξ hξ hnc hℓ, Polynomial.map_pow,
      Polynomial.map_sub, map_X, Polynomial.map_one, IsRoot.def, eval_pow, eval_sub, eval_X,
      eval_one, sq_eq_zero_iff] at hμ
    exact sub_eq_zero.mp hμ
  · refine ⟨fun heq ↦ absurd heq hℓ, fun _ ↦ ?_⟩
    obtain ⟨u, v, huv⟩ := exists_sq_add_sq_eq_neg_one p
    let e := hurwitzPrimeClassEquivProj1 hp2 huv
    let _ : Fintype (Projectivization (ZMod p) (Fin 2 → ZMod p)) :=
      Fintype.ofEquiv (HurwitzPrimeClass p) e
    let N := (quatToMat2 hp2 huv (modPRingHom p hp2 ξ))ᵀ
    have hq0 : (q : ZMod p) ≠ 0 := zmod_prime_ne_zero_ck hq hpq
    have hN_det_eq : N.det = (q : ZMod p) := by
      simp only [N, Matrix.det_transpose, det_quatToMat2, normSq_modPRingHom, hξ, Int.cast_natCast]
    have hN_det : N.det ≠ 0 := by rw [hN_det_eq]; exact hq0
    have hN_tr_eq : N.trace = (tr ξ : ZMod p) := by
      simp only [N, Matrix.trace_transpose, trace_quatToMat2, two_mul_re_modPRingHom]
    have hconj : e.permCongr (metacommutationPerm hp hq hpq ξ hξ) = proj2Perm N hN_det := by
      apply Equiv.ext; intro x; rw [Equiv.permCongr_apply]
      have hx := hurwitzPrimeClassEquivProj1_metacommutationPerm hp2 hq hpq huv ξ hξ hN_det
        (e.symm x)
      rw [e.apply_symm_apply] at hx; exact hx
    have hord_eq : nonTrivialCycleLength hp2 hq hpq ξ hξ hnc = orderOf (proj2Perm N hN_det) := by
      change orderOf (metacommutationPerm hp hq hpq ξ hξ) = _
      rw [← hconj]
      symm
      rw [orderOf_eq_orderOf_iff]
      intro n
      rw [permCongr_pow]
      constructor
      · intro hn
        apply e.permCongr.injective
        rw [hn]; ext x; simp
      · intro hn
        rw [hn]; ext x; simp
    have hpoly_eq : charQuadPoly p q ξ = X ^ 2 + C (2 - N.trace ^ 2 * N.det⁻¹) * X + 1 := by
      rw [charQuadPoly_def, hN_tr_eq, hN_det_eq]
    rw [hpoly_eq] at hμ
    by_cases hsq_disc : IsSquare (N.trace ^ 2 - 4 * N.det)
    · obtain ⟨s, hs⟩ := hsq_disc
      have hs' : s ^ 2 = N.trace ^ 2 - 4 * N.det := by rw [sq, hs]
      by_cases hs0 : s = 0
      · exfalso
        have hdisc0 : N.trace ^ 2 - 4 * N.det = 0 := by rw [← hs', hs0, zero_pow two_ne_zero]
        have hdiv : (p : ℤ) ∣ tr ξ ^ 2 - 4 * (q : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h1 := quatToMat2_trace_sq_sub_four_det hp2 huv ξ hξ
          change N.trace ^ 2 - 4 * N.det = _ at h1
          rw [← h1, hdisc0]
        exact hℓ ((nonTrivialCycleLength_eq_prime_iff hp2 hq hpq ξ hξ hnc).mpr hdiv)
      · obtain ⟨_, l, _, _, hct, _, hprim⟩ := proj2Perm_disc_sq.{_} hp2 N hN_det hs0 hs'
        have hl_eq : l = orderOf (proj2Perm N hN_det) := by
          rw [← Equiv.Perm.lcm_cycleType, hct]
          have hns : ¬ ∃ c : ZMod p, N = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := fun hc ↦
            hnc ((mat2_transpose_isScalar_iff hp2 huv ξ).mp hc)
          have hne1 : proj2Perm N hN_det ≠ 1 := fun h1 ↦
            hns ((proj2Perm_eq_one_iff N hN_det).mp h1)
          have hpos_card : (proj2Perm N hN_det).cycleType.card ≠ 0 := fun h0 ↦
            hne1 (Equiv.Perm.card_cycleType_eq_zero.mp h0)
          rw [hct, Multiset.card_replicate] at hpos_card
          have hd1 : l ∣ (Multiset.replicate ((p - 1) / l) l).lcm :=
            Multiset.dvd_lcm (Multiset.mem_replicate.mpr ⟨hpos_card, rfl⟩)
          have hd2 : (Multiset.replicate ((p - 1) / l) l).lcm ∣ l :=
            Multiset.lcm_dvd.mpr fun c hc ↦ by rw [Multiset.mem_replicate] at hc; rw [hc.2]
          exact Nat.dvd_antisymm hd1 hd2
        rw [hord_eq, ← hl_eq]
        exact hprim L μ hμ
    · have hdisc_all : ∀ s : ZMod p, s ^ 2 ≠ N.trace ^ 2 - 4 * N.det := fun s hs ↦
        hsq_disc ⟨s, by rw [← sq, hs]⟩
      obtain ⟨_, l, _, _, hct, _, hprim⟩ := proj2Perm_disc_nonsq.{_} hp2 N hN_det hdisc_all
      have hl_eq : l = orderOf (proj2Perm N hN_det) := by
        rw [← Equiv.Perm.lcm_cycleType, hct]
        have hns : ¬ ∃ c : ZMod p, N = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := fun hc ↦
          hnc ((mat2_transpose_isScalar_iff hp2 huv ξ).mp hc)
        have hne1 : proj2Perm N hN_det ≠ 1 := fun h1 ↦
          hns ((proj2Perm_eq_one_iff N hN_det).mp h1)
        have hpos_card : (proj2Perm N hN_det).cycleType.card ≠ 0 := fun h0 ↦
          hne1 (Equiv.Perm.card_cycleType_eq_zero.mp h0)
        rw [hct, Multiset.card_replicate] at hpos_card
        have hd1 : l ∣ (Multiset.replicate ((p + 1) / l) l).lcm :=
          Multiset.dvd_lcm (Multiset.mem_replicate.mpr ⟨hpos_card, rfl⟩)
        have hd2 : (Multiset.replicate ((p + 1) / l) l).lcm ∣ l :=
          Multiset.lcm_dvd.mpr fun c hc ↦ by rw [Multiset.mem_replicate] at hc; rw [hc.2]
        exact Nat.dvd_antisymm hd1 hd2
      rw [hord_eq, ← hl_eq]
      exact hprim L μ hμ

end Papers.arxiv_2504_08709
