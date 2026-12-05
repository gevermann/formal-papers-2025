module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.Tactic.Ring

/-!
# Cyclic Shift Polynomial Bridge and Parity-Check Factor Conditions

Polynomial divisibility characterizations of cyclic shift linear independence and parity-check
factor invariants for cyclic codes (`arXiv:2511.15207v1`):

* **Cyclic shift polynomial bridge**: `cyclicShiftAct`, `codewordToPoly_cyclicShift_pow_dvd`,
  `X_pow_mul_codewordToPoly_cyclicShiftAct_dvd`, `dvd_mul_codewordToPoly_iff`, and
  `linearIndependent_cyclicShifts_of_dvd`.
* **Parity-check factor invariants**: `HasIrredFactorDegGeTwo`, `AtMostOneLinearFactor`,
  `kappaDeg` ($\kappa(g(x))$), `natDegree_div_gcd_ge_kappaDeg`,
  `linearIndependent_cyclicShifts_of_mem_cyclicCode`, and
  `linearIndependent_cyclicShift_pow_of_mem_cyclicCode`.

## Source correspondence

* Section II.E (lines 376–386) and Section IV.B of `arXiv:2511.15207v1`.

## Formalization Notes

* In Section IV.B (`\label{Theo_SBDH_lower_bounds}` proof, lines 1175–1177), bounding
  $\deg(\Delta(x)) \le n - \kappa(g(x))$ for codewords of Hamming weight $< n$ requires `h` to
  have at most one linear factor counted with multiplicity (`AtMostOneLinearFactor h`) and at least
  one irreducible factor of degree $\ge 2$ (`HasIrredFactorDegGeTwo h`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2511_15207

/-! ### 1. Cyclic shift and polynomial ring bridge -/

section CyclicShiftBridge

/-- Left cyclic coordinate shift on `Fin n → F`, sending `i ↦ v (TauCeti.cyclicShiftPerm n i)`,
corresponding to $\pi(i) = (i + 1) \bmod n$. -/
def cyclicShiftAct {F : Type*} {n : ℕ} (v : Fin n → F) : Fin n → F :=
  fun i ↦ v (TauCeti.cyclicShiftPerm n i)

/-- Defining equation for `cyclicShiftAct`. -/
theorem cyclicShiftAct_def {F : Type*} {n : ℕ} (v : Fin n → F) :
    cyclicShiftAct v = fun i ↦ v (TauCeti.cyclicShiftPerm n i) := (rfl)

/-- Coordinate evaluation of `cyclicShiftAct`. -/
@[simp, grind =]
theorem cyclicShiftAct_apply {F : Type*} {n : ℕ} (v : Fin n → F) (i : Fin n) :
    cyclicShiftAct v i = v (TauCeti.cyclicShiftPerm n i) := (rfl)

/-- Right cyclic shift `TauCeti.cyclicShift F n` is a left inverse to `cyclicShiftAct`. -/
@[simp]
theorem cyclicShift_cyclicShiftAct {F : Type*} [Semiring F] {n : ℕ} (v : Fin n → F) :
    TauCeti.cyclicShift F n (cyclicShiftAct v) = v := by
  ext i
  simp [TauCeti.cyclicShift_apply, cyclicShiftAct_apply]

/-- Iterating `TauCeti.cyclicShift F n` `r` times cancels `r` applications of `cyclicShiftAct`. -/
theorem cyclicShift_pow_cyclicShiftAct_iterate {F : Type*} [Semiring F] {n : ℕ} (r : ℕ)
    (v : Fin n → F) :
    (TauCeti.cyclicShift F n ^ r) ((cyclicShiftAct^[r]) v) = v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ', Function.comp_apply, pow_succ, mul_apply_eq_comp,
      cyclicShift_cyclicShiftAct, ih]

/-- For any `r : ℕ` and `v : Fin n → F` (`n ≠ 0`),
`(X ^ n - 1) ∣ (codewordToPoly ((cyclicShift F n ^ r) v) - X ^ r * codewordToPoly v)`. -/
theorem codewordToPoly_cyclicShift_pow_dvd {F : Type*} [CommRing F] {n : ℕ} [NeZero n]
    (v : Fin n → F) (r : ℕ) :
    (X ^ n - 1 : F[X]) ∣
      (TauCeti.codewordToPoly ((TauCeti.cyclicShift F n ^ r) v) -
        X ^ r * TauCeti.codewordToPoly v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.codewordToPoly_cyclicShift]
    set u := (TauCeti.cyclicShift F n ^ r) v
    set c : F := u ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    have hid : X * TauCeti.codewordToPoly u - C c * (X ^ n - 1) -
        X ^ (r + 1) * TauCeti.codewordToPoly v =
        X * (TauCeti.codewordToPoly u - X ^ r * TauCeti.codewordToPoly v) -
          C c * (X ^ n - 1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right ih X) (dvd_mul_left _ _)

/-- For any `r : ℕ` and `v : Fin n → F` (`n ≠ 0`),
`(X ^ n - 1) ∣ (X ^ r * codewordToPoly ((cyclicShiftAct^[r]) v) - codewordToPoly v)`. -/
theorem X_pow_mul_codewordToPoly_cyclicShiftAct_dvd {F : Type*} [CommRing F] {n : ℕ} [NeZero n]
    (v : Fin n → F) (r : ℕ) :
    (X ^ n - 1 : F[X]) ∣
      (X ^ r * TauCeti.codewordToPoly ((cyclicShiftAct^[r]) v) -
        TauCeti.codewordToPoly v) := by
  have h := codewordToPoly_cyclicShift_pow_dvd ((cyclicShiftAct^[r]) v) r
  rw [cyclicShift_pow_cyclicShiftAct_iterate] at h
  simpa only [neg_sub] using dvd_neg.mpr h

/-- Divisibility equivalence modulo `X ^ n - 1`: letting
`q₁ = (X ^ n - 1) / EuclideanDomain.gcd (X ^ n - 1) (codewordToPoly v)`, we have
`(X ^ n - 1) ∣ P * codewordToPoly v ↔ q₁ ∣ P` for every `P : F[X]`. -/
theorem dvd_mul_codewordToPoly_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    (v : Fin n → F) (P : F[X]) :
    (X ^ n - 1 : F[X]) ∣ P * TauCeti.codewordToPoly v ↔
      ((X ^ n - 1 : F[X]) /
        EuclideanDomain.gcd (X ^ n - 1 : F[X]) (TauCeti.codewordToPoly v)) ∣ P := by
  set f : F[X] := X ^ n - 1
  set c : F[X] := TauCeti.codewordToPoly v
  set Δ : F[X] := EuclideanDomain.gcd f c
  set q₁ : F[X] := f / Δ
  set c₁ : F[X] := c / Δ
  have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
  have hf_eq : f = Δ * q₁ :=
    (EuclideanDomain.mul_div_cancel'
      (fun hΔ ↦ hf0 (zero_dvd_iff.mp (hΔ ▸ EuclideanDomain.gcd_dvd_left f c)))
      (EuclideanDomain.gcd_dvd_left f c)).symm
  have hΔ0 : Δ ≠ 0 := fun hΔ ↦ hf0 (by rw [hf_eq, hΔ, zero_mul])
  have hc_eq : c = Δ * c₁ :=
    (EuclideanDomain.mul_div_cancel' hΔ0 (EuclideanDomain.gcd_dvd_right f c)).symm
  have hcop : IsCoprime q₁ c₁ := by
    set A : F[X] := EuclideanDomain.gcdA f c
    set B : F[X] := EuclideanDomain.gcdB f c
    refine ⟨A, B, ?_⟩
    apply mul_left_cancel₀ hΔ0
    have hbez : Δ = f * A + c * B := EuclideanDomain.gcd_eq_gcd_ab f c
    calc
      Δ * (A * q₁ + B * c₁) = (Δ * q₁) * A + (Δ * c₁) * B := by ring
      _ = f * A + c * B := by rw [← hf_eq, ← hc_eq]
      _ = Δ := hbez.symm
      _ = Δ * 1 := (mul_one Δ).symm
  rw [hf_eq, hc_eq, show P * (Δ * c₁) = Δ * (P * c₁) by ring, mul_dvd_mul_iff_left hΔ0]
  exact ⟨fun hdvd ↦ hcop.dvd_of_dvd_mul_right hdvd, fun hdvd ↦ dvd_mul_of_dvd_left hdvd c₁⟩

private lemma linearIndependent_cyclicShiftAct_of_iff {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (v : Fin n → F) {q₁ : F[X]}
    (hiff : ∀ P : F[X], (X ^ n - 1 : F[X]) ∣ P * TauCeti.codewordToPoly v ↔ q₁ ∣ P)
    {m : ℕ} (hm : m ≤ q₁.natDegree) :
    LinearIndependent F (fun r : Fin m ↦ (cyclicShiftAct^[r.1]) v) := by
  cases m with
  | zero => exact Fintype.linearIndependent_iff.mpr fun _ _ r ↦ Fin.elim0 r
  | succ m' =>
    rw [Fintype.linearIndependent_iff]
    intro α hsum
    set P : F[X] := ∑ r : Fin (m' + 1), C (α r) * X ^ (m' - r.1)
    have hP_dvd : q₁ ∣ P := by
      rw [← hiff]
      have hsub : P * TauCeti.codewordToPoly v -
          X ^ m' * ∑ r : Fin (m' + 1), C (α r) *
            TauCeti.codewordToPoly ((cyclicShiftAct^[r.1]) v) =
          ∑ r : Fin (m' + 1), C (α r) * X ^ (m' - r.1) *
            (TauCeti.codewordToPoly v -
              X ^ r.1 * TauCeti.codewordToPoly ((cyclicShiftAct^[r.1]) v)) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hexp : (X ^ m' : F[X]) = X ^ (m' - r.1) * X ^ r.1 := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ r.2)]
        calc
          C (α r) * X ^ (m' - r.1) * TauCeti.codewordToPoly v -
              X ^ m' * (C (α r) * TauCeti.codewordToPoly ((cyclicShiftAct^[r.1]) v))
            = C (α r) * X ^ (m' - r.1) * TauCeti.codewordToPoly v -
                (X ^ (m' - r.1) * X ^ r.1) *
                  (C (α r) * TauCeti.codewordToPoly ((cyclicShiftAct^[r.1]) v)) := by
              rw [← hexp]
          _ = C (α r) * X ^ (m' - r.1) *
                (TauCeti.codewordToPoly v -
                  X ^ r.1 * TauCeti.codewordToPoly ((cyclicShiftAct^[r.1]) v)) := by ring
      have hzero_poly : (∑ r : Fin (m' + 1), C (α r) *
          TauCeti.codewordToPoly ((cyclicShiftAct^[r.1]) v)) = 0 := by
        have h1 := congrArg TauCeti.codewordToPoly hsum
        rw [map_sum, map_zero] at h1
        simpa only [map_smul, smul_eq_C_mul] using h1
      rw [hzero_poly, mul_zero, sub_zero] at hsub
      rw [hsub]
      refine Finset.dvd_sum fun r _ ↦ dvd_mul_of_dvd_right ?_ _
      simpa only [neg_sub] using dvd_neg.mpr (X_pow_mul_codewordToPoly_cyclicShiftAct_dvd v r.1)
    have hP0 : P = 0 := by
      by_contra hPne
      have hdeg_le : P.natDegree ≤ m' := by
        refine natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
        calc
          (C (α r) * X ^ (m' - r.1)).natDegree
              ≤ (C (α r)).natDegree + (X ^ (m' - r.1) : F[X]).natDegree := natDegree_mul_le
          _ ≤ 0 + (m' - r.1) := by
            rw [natDegree_C]; exact Nat.add_le_add le_rfl (natDegree_X_pow_le _)
          _ ≤ m' := by omega
      have hq_le : q₁.natDegree ≤ P.natDegree := natDegree_le_of_dvd hP_dvd hPne
      omega
    intro r
    have hcoeff := congrArg (fun f : F[X] ↦ f.coeff (m' - r.1)) hP0
    rw [coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow] at hcoeff
    rw [Finset.sum_eq_single r] at hcoeff
    · simpa using hcoeff
    · intro r' _ hr'
      have hne : m' - r'.1 ≠ m' - r.1 := fun heq ↦ hr' (Fin.ext (by omega))
      simp [hne.symm]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma linearIndependent_cyclicShift_pow_of_iff {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (v : Fin n → F) {q₁ : F[X]}
    (hiff : ∀ P : F[X], (X ^ n - 1 : F[X]) ∣ P * TauCeti.codewordToPoly v ↔ q₁ ∣ P)
    {m : ℕ} (hm : m ≤ q₁.natDegree) :
    LinearIndependent F (fun r : Fin m ↦ (TauCeti.cyclicShift F n ^ r.1) v) := by
  cases m with
  | zero => exact Fintype.linearIndependent_iff.mpr fun _ _ r ↦ Fin.elim0 r
  | succ m' =>
    rw [Fintype.linearIndependent_iff]
    intro α hsum
    set P : F[X] := ∑ r : Fin (m' + 1), C (α r) * X ^ r.1
    have hP_dvd : q₁ ∣ P := by
      rw [← hiff]
      have hsub : (∑ r : Fin (m' + 1), C (α r) *
            TauCeti.codewordToPoly ((TauCeti.cyclicShift F n ^ r.1) v)) -
          P * TauCeti.codewordToPoly v =
          ∑ r : Fin (m' + 1), C (α r) *
            (TauCeti.codewordToPoly ((TauCeti.cyclicShift F n ^ r.1) v) -
              X ^ r.1 * TauCeti.codewordToPoly v) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hzero_poly : (∑ r : Fin (m' + 1), C (α r) *
          TauCeti.codewordToPoly ((TauCeti.cyclicShift F n ^ r.1) v)) = 0 := by
        have h1 := congrArg TauCeti.codewordToPoly hsum
        rw [map_sum, map_zero] at h1
        simpa only [map_smul, smul_eq_C_mul] using h1
      rw [hzero_poly, zero_sub] at hsub
      have hdvd_neg : (X ^ n - 1 : F[X]) ∣ -(P * TauCeti.codewordToPoly v) := by
        rw [hsub]
        exact Finset.dvd_sum fun r _ ↦
          dvd_mul_of_dvd_right (codewordToPoly_cyclicShift_pow_dvd v r.1) _
      exact dvd_neg.mp hdvd_neg
    have hP0 : P = 0 := by
      by_contra hPne
      have hdeg_le : P.natDegree ≤ m' := by
        refine natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
        calc
          (C (α r) * X ^ r.1).natDegree
              ≤ (C (α r)).natDegree + (X ^ r.1 : F[X]).natDegree := natDegree_mul_le
          _ ≤ 0 + r.1 := by
            rw [natDegree_C]; exact Nat.add_le_add le_rfl (natDegree_X_pow_le _)
          _ ≤ m' := by omega
      have hq_le : q₁.natDegree ≤ P.natDegree := natDegree_le_of_dvd hP_dvd hPne
      omega
    intro r
    have hcoeff := congrArg (fun f : F[X] ↦ f.coeff r.1) hP0
    rw [coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow] at hcoeff
    rw [Finset.sum_eq_single r] at hcoeff
    · simpa using hcoeff
    · intro r' _ hr'
      have hne : r'.1 ≠ r.1 := fun heq ↦ hr' (Fin.ext heq)
      simp [hne.symm]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- General polynomial-divisibility linear independence criterion for cyclic shifts: if `q₁`
satisfies `(X ^ n - 1) ∣ P * codewordToPoly v ↔ q₁ ∣ P` for all `P` and `m ≤ q₁.natDegree`, then
both the left cyclic shifts `(cyclicShiftAct^[r.1]) v` and the right cyclic shifts
`(cyclicShift F n ^ r.1) v` (`r : Fin m`) are `F`-linearly independent. -/
theorem linearIndependent_cyclicShifts_of_dvd_iff {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (v : Fin n → F) {q₁ : F[X]}
    (hiff : ∀ P : F[X], (X ^ n - 1 : F[X]) ∣ P * TauCeti.codewordToPoly v ↔ q₁ ∣ P)
    {m : ℕ} (hm : m ≤ q₁.natDegree) :
    LinearIndependent F (fun r : Fin m ↦ (cyclicShiftAct^[r.1]) v) ∧
      LinearIndependent F (fun r : Fin m ↦ (TauCeti.cyclicShift F n ^ r.1) v) :=
  ⟨linearIndependent_cyclicShiftAct_of_iff v hiff hm,
    linearIndependent_cyclicShift_pow_of_iff v hiff hm⟩

/-- Exact polynomial-to-codeword linear independence criterion: for `v : Fin n → F` (`n ≠ 0`) and
`m ≤ ((X ^ n - 1) / gcd (X ^ n - 1) (codewordToPoly v)).natDegree`, both the left cyclic shifts
`(cyclicShiftAct^[r.1]) v` and the right cyclic shifts `(cyclicShift F n ^ r.1) v` (`r : Fin m`)
are `F`-linearly independent. -/
theorem linearIndependent_cyclicShifts_of_dvd {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n] (v : Fin n → F) {m : ℕ}
    (hm : m ≤ ((X ^ n - 1 : F[X]) /
      EuclideanDomain.gcd (X ^ n - 1 : F[X]) (TauCeti.codewordToPoly v)).natDegree) :
    LinearIndependent F (fun r : Fin m ↦ (cyclicShiftAct^[r.1]) v) ∧
      LinearIndependent F (fun r : Fin m ↦ (TauCeti.cyclicShift F n ^ r.1) v) :=
  linearIndependent_cyclicShifts_of_dvd_iff v (dvd_mul_codewordToPoly_iff v) hm

end CyclicShiftBridge

/-! ### 2. Parity-check polynomial factor conditions and $\kappa(g(x))$ -/

section ParityCheckFactorCondition

/-- A polynomial `h : F[X]` has at least one irreducible factor of degree `≥ 2`. -/
def HasIrredFactorDegGeTwo {F : Type*} [Field F] (h : F[X]) : Prop :=
  ∃ p : F[X], Irreducible p ∧ p ∣ h ∧ 2 ≤ p.natDegree

/-- Defining characterization of `HasIrredFactorDegGeTwo`. -/
theorem hasIrredFactorDegGeTwo_def {F : Type*} [Field F] (h : F[X]) :
    HasIrredFactorDegGeTwo h ↔ ∃ p : F[X], Irreducible p ∧ p ∣ h ∧ 2 ≤ p.natDegree := Iff.rfl

/-- Unfolding `HasIrredFactorDegGeTwo` to an existential over irreducible factors. -/
@[simp, grind =]
theorem hasIrredFactorDegGeTwo_iff {F : Type*} [Field F] {h : F[X]} :
    HasIrredFactorDegGeTwo h ↔ ∃ p : F[X], Irreducible p ∧ p ∣ h ∧ 2 ≤ p.natDegree := Iff.rfl

/-- A polynomial `h : F[X]` has at most one monic degree-1 factor counted with multiplicity. -/
def AtMostOneLinearFactor {F : Type*} [Field F] (h : F[X]) : Prop :=
  ∀ p q : F[X], p.Monic → q.Monic → p.natDegree = 1 → q.natDegree = 1 →
    p ∣ h → q ∣ h → p = q ∧ ¬ (p ^ 2 ∣ h)

/-- Defining characterization of `AtMostOneLinearFactor`. -/
theorem atMostOneLinearFactor_def {F : Type*} [Field F] (h : F[X]) :
    AtMostOneLinearFactor h ↔
      ∀ p q : F[X], p.Monic → q.Monic → p.natDegree = 1 → q.natDegree = 1 →
        p ∣ h → q ∣ h → p = q ∧ ¬ (p ^ 2 ∣ h) := Iff.rfl

/-- Unfolding `AtMostOneLinearFactor`. -/
@[simp, grind =]
theorem atMostOneLinearFactor_iff {F : Type*} [Field F] {h : F[X]} :
    AtMostOneLinearFactor h ↔
      ∀ p q : F[X], p.Monic → q.Monic → p.natDegree = 1 → q.natDegree = 1 →
        p ∣ h → q ∣ h → p = q ∧ ¬ (p ^ 2 ∣ h) := Iff.rfl

/-- `AtMostOneLinearFactor` passes to divisors. -/
theorem AtMostOneLinearFactor.of_dvd {F : Type*} [Field F] {f h : F[X]}
    (hh : AtMostOneLinearFactor h) (hfh : f ∣ h) : AtMostOneLinearFactor f := by
  intro p q hp hq hp1 hq1 hpf hqf
  obtain ⟨hpq, hnsq⟩ := hh p q hp hq hp1 hq1 (dvd_trans hpf hfh) (dvd_trans hqf hfh)
  exact ⟨hpq, fun hsq ↦ hnsq (dvd_trans hsq hfh)⟩

/-- Minimum degree among irreducible factors of `h` of degree `≥ 2` (and `0` if none exist). -/
noncomputable def kappaDeg {F : Type*} [Field F] (h : F[X]) : ℕ :=
  sInf {d : ℕ | ∃ p : F[X], Irreducible p ∧ p ∣ h ∧ 2 ≤ p.natDegree ∧ p.natDegree = d}

/-- Defining equation for `kappaDeg`. -/
theorem kappaDeg_def {F : Type*} [Field F] (h : F[X]) :
    kappaDeg h =
      sInf {d : ℕ | ∃ p : F[X], Irreducible p ∧ p ∣ h ∧ 2 ≤ p.natDegree ∧ p.natDegree = d} :=
  (rfl)

/-- Every irreducible factor `p ∣ h` of degree `≥ 2` bounds `kappaDeg h` from above. -/
theorem kappaDeg_le_of_dvd {F : Type*} [Field F] {h p : F[X]}
    (hp : Irreducible p) (hph : p ∣ h) (hp2 : 2 ≤ p.natDegree) :
    kappaDeg h ≤ p.natDegree :=
  Nat.sInf_le ⟨p, hp, hph, hp2, rfl⟩

/-- When `HasIrredFactorDegGeTwo h` holds, `kappaDeg h` is attained by an irreducible factor of `h`
of degree `≥ 2`. -/
theorem exists_irred_dvd_natDegree_eq_kappaDeg {F : Type*} [Field F] {h : F[X]}
    (hh : HasIrredFactorDegGeTwo h) :
    ∃ p : F[X], Irreducible p ∧ p ∣ h ∧ 2 ≤ p.natDegree ∧ p.natDegree = kappaDeg h := by
  obtain ⟨p, hp, hph, hp2⟩ := hh
  exact Nat.sInf_mem
    (s := {d : ℕ | ∃ p : F[X], Irreducible p ∧ p ∣ h ∧ 2 ≤ p.natDegree ∧ p.natDegree = d})
    ⟨p.natDegree, p, hp, hph, hp2, rfl⟩

private lemma exists_irreducible_dvd_of_natDegree_pos {F : Type*} [Field F] :
    ∀ d : ℕ, ∀ f : F[X], f.natDegree = d → 0 < d → ∃ p : F[X], Irreducible p ∧ p ∣ f
  | d, f, hd, hpos => by
    by_cases hirr : Irreducible f
    · exact ⟨f, hirr, dvd_rfl⟩
    · have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hd; omega
      have hnu : ¬ IsUnit f := fun hu ↦ by
        have := natDegree_eq_zero_of_isUnit hu
        omega
      rw [irreducible_iff] at hirr
      push Not at hirr
      obtain ⟨a, b, rfl, hna, hnb⟩ := hirr hnu
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hf0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hf0
      have ha_pos : 0 < a.natDegree := by
        by_contra ha_le
        have ha_deg : a.natDegree = 0 := by omega
        have haC := eq_C_of_natDegree_eq_zero ha_deg
        have ha_c0 : a.coeff 0 ≠ 0 := fun hc ↦ ha0 (by rw [haC, hc, map_zero])
        exact hna (haC ▸ isUnit_C.mpr ha_c0.isUnit)
      have hb_pos : 0 < b.natDegree := by
        by_contra hb_le
        have hb_deg : b.natDegree = 0 := by omega
        have hbC := eq_C_of_natDegree_eq_zero hb_deg
        have hb_c0 : b.coeff 0 ≠ 0 := fun hc ↦ hb0 (by rw [hbC, hc, map_zero])
        exact hnb (hbC ▸ isUnit_C.mpr hb_c0.isUnit)
      have hmul_deg : a.natDegree + b.natDegree = d := by
        rw [← natDegree_mul ha0 hb0, hd]
      obtain ⟨p, hp_irr, hp_dvd⟩ :=
        exists_irreducible_dvd_of_natDegree_pos a.natDegree a rfl ha_pos
      exact ⟨p, hp_irr, dvd_mul_of_dvd_left hp_dvd b⟩

private lemma natDegree_pos_of_irreducible {F : Type*} [Field F] {p : F[X]}
    (hp : Irreducible p) : 0 < p.natDegree := by
  by_contra hle
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpdeg : p.natDegree = 0 := by omega
  have hpC := eq_C_of_natDegree_eq_zero hpdeg
  have hpc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp0 (by rw [hpC, hc, map_zero])
  exact hp.not_isUnit (hpC ▸ isUnit_C.mpr hpc0.isUnit)

private lemma exists_monic_dvd_of_natDegree_eq_one {F : Type*} [Field F] {p : F[X]}
    (hp1 : p.natDegree = 1) :
    ∃ p₀ : F[X], p₀.Monic ∧ p₀.natDegree = 1 ∧ p₀ ∣ p ∧ p ∣ p₀ := by
  have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp1
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  refine ⟨C p.leadingCoeff⁻¹ * p, ?_, ?_, ?_, ⟨C p.leadingCoeff⁻¹, mul_comm _ _⟩⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  · rw [natDegree_C_mul (inv_ne_zero hlc), hp1]
  · refine ⟨C p.leadingCoeff, ?_⟩
    rw [mul_comm _ p, mul_assoc, ← map_mul, inv_mul_cancel₀ hlc, map_one, mul_one]

private lemma exists_irred_deg_ge_two_of_atMostOneLinearFactor {F : Type*} [Field F] {f : F[X]}
    (hf0 : f ≠ 0) (hf2 : 2 ≤ f.natDegree) (hlin : AtMostOneLinearFactor f) :
    ∃ p : F[X], Irreducible p ∧ p ∣ f ∧ 2 ≤ p.natDegree := by
  obtain ⟨p, hp_irr, hp_dvd⟩ :=
    exists_irreducible_dvd_of_natDegree_pos f.natDegree f rfl (by omega)
  have hp_pos : 0 < p.natDegree := natDegree_pos_of_irreducible hp_irr
  by_cases hp2 : 2 ≤ p.natDegree
  · exact ⟨p, hp_irr, hp_dvd, hp2⟩
  · have hp1 : p.natDegree = 1 := by omega
    obtain ⟨p₀, hp₀_mon, hp₀_deg, hp₀_dvd_p, hp_dvd_p₀⟩ :=
      exists_monic_dvd_of_natDegree_eq_one hp1
    obtain ⟨g, rfl⟩ := dvd_trans hp₀_dvd_p hp_dvd
    have hp₀0 : p₀ ≠ 0 := left_ne_zero_of_mul hf0
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hf0
    have hg_pos : 0 < g.natDegree := by
      have hmul := natDegree_mul hp₀0 hg0
      omega
    obtain ⟨q, hq_irr, hq_dvd⟩ :=
      exists_irreducible_dvd_of_natDegree_pos g.natDegree g rfl hg_pos
    have hq_pos : 0 < q.natDegree := natDegree_pos_of_irreducible hq_irr
    by_cases hq2 : 2 ≤ q.natDegree
    · exact ⟨q, hq_irr, dvd_mul_of_dvd_right hq_dvd p₀, hq2⟩
    · have hq1 : q.natDegree = 1 := by omega
      obtain ⟨q₀, hq₀_mon, hq₀_deg, hq₀_dvd_q, _⟩ :=
        exists_monic_dvd_of_natDegree_eq_one hq1
      have hq₀_dvd_g : q₀ ∣ g := dvd_trans hq₀_dvd_q hq_dvd
      obtain ⟨hpq, hnsq⟩ := hlin p₀ q₀ hp₀_mon hq₀_mon hp₀_deg hq₀_deg
        ⟨g, rfl⟩ (dvd_mul_of_dvd_right hq₀_dvd_g p₀)
      have hp₀_dvd_g : p₀ ∣ g := hpq ▸ hq₀_dvd_g
      have hsq : p₀ ^ 2 ∣ p₀ * g := by
        rw [sq]
        exact mul_dvd_mul_left p₀ hp₀_dvd_g
      exact absurd hsq hnsq

/-- For a nonzero codeword `c` of Hamming weight `< n` in `cyclicCodeOfGenPoly n g` where
`g * h = X ^ n - 1`, `AtMostOneLinearFactor h`, and `HasIrredFactorDegGeTwo h`, the degree of
`(X ^ n - 1) / gcd (X ^ n - 1) (codewordToPoly c)` is at least `kappaDeg h`. -/
theorem natDegree_div_gcd_ge_kappaDeg {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n] {g h : F[X]} (hgh : g * h = X ^ n - 1)
    (hlin : AtMostOneLinearFactor h) (hirr : HasIrredFactorDegGeTwo h)
    {c : Fin n → F} (hc : c ∈ TauCeti.cyclicCodeOfGenPoly n g) (hc0 : c ≠ 0)
    (hcw : hammingNorm c < n) :
    kappaDeg h ≤ ((X ^ n - 1 : F[X]) /
      EuclideanDomain.gcd (X ^ n - 1 : F[X]) (TauCeti.codewordToPoly c)).natDegree := by
  obtain ⟨p₀, _, _, _, hp₀_eq⟩ := exists_irred_dvd_natDegree_eq_kappaDeg hirr
  rw [← hp₀_eq]
  set f : F[X] := X ^ n - 1
  set cp : F[X] := TauCeti.codewordToPoly c
  set Δ : F[X] := EuclideanDomain.gcd f cp
  set q₁ : F[X] := f / Δ
  have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
  have hg_dvd_f : g ∣ f := ⟨h, hgh.symm⟩
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd_f
  have hΔ0 : Δ ≠ 0 := fun hΔ ↦ hf0 (zero_dvd_iff.mp (hΔ ▸ EuclideanDomain.gcd_dvd_left f cp))
  have hf_eq : Δ * q₁ = f :=
    EuclideanDomain.mul_div_cancel' hΔ0 (EuclideanDomain.gcd_dvd_left f cp)
  have hq₁0 : q₁ ≠ 0 := fun hq ↦ hf0 (by rw [← hf_eq, hq, mul_zero])
  have hg_dvd_Δ : g ∣ Δ :=
    EuclideanDomain.dvd_gcd hg_dvd_f (TauCeti.mem_cyclicCodeOfGenPoly.mp hc)
  have hq₁_dvd_h : q₁ ∣ h := by
    obtain ⟨u, hu⟩ := hg_dvd_Δ
    refine ⟨u, mul_left_cancel₀ hg0 ?_⟩
    calc
      g * h = f := hgh
      _ = Δ * q₁ := hf_eq.symm
      _ = g * (q₁ * u) := by rw [hu]; ring
  have hq₁_ne_zero : q₁.natDegree ≠ 0 := by
    intro hdeg0
    have hqC := eq_C_of_natDegree_eq_zero hdeg0
    have hqc0 : q₁.coeff 0 ≠ 0 := fun h0 ↦ hq₁0 (by rw [hqC, h0, map_zero])
    have hunit : IsUnit q₁ := hqC ▸ isUnit_C.mpr hqc0.isUnit
    have hf_dvd_Δ : f ∣ Δ := by
      obtain ⟨v, hv⟩ := hunit.exists_left_inv
      exact ⟨v, by rw [← hf_eq, mul_assoc, mul_comm q₁ v, hv, mul_one]⟩
    have hf_dvd_cp : f ∣ cp := dvd_trans hf_dvd_Δ (EuclideanDomain.gcd_dvd_right f cp)
    have hmem_bot : c ∈ TauCeti.cyclicCodeOfGenPoly n (X ^ n - 1 : F[X]) :=
      TauCeti.mem_cyclicCodeOfGenPoly.mpr hf_dvd_cp
    rw [TauCeti.cyclicCodeOfGenPoly_X_pow_sub_one, Submodule.mem_bot] at hmem_bot
    exact hc0 hmem_bot
  have hq₁_ne_one : q₁.natDegree ≠ 1 := by
    intro hdeg1
    have hlc : q₁.coeff 1 ≠ 0 := by
      have h := leadingCoeff_ne_zero.mpr hq₁0
      rwa [leadingCoeff, hdeg1] at h
    set α : F := -q₁.coeff 0 / q₁.coeff 1
    have hq₁_eq : q₁ = C (q₁.coeff 1) * (X - C α) := by
      ext k
      rw [coeff_C_mul, coeff_sub, coeff_X, coeff_C]
      rcases k with _ | _ | k
      · simp
        dsimp [α]
        field_simp
      · simp
      · have hlt : q₁.natDegree < k + 2 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hlt]
        simp
    have hq₁_dvd_lin : q₁ ∣ (X - C α) := by
      refine ⟨C (q₁.coeff 1)⁻¹, ?_⟩
      nth_rw 1 [hq₁_eq]
      rw [mul_assoc, mul_comm (X - C α), ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hlc, map_one, one_mul]
    have hf_dvd_mul : f ∣ (X - C α) * cp :=
      (dvd_mul_codewordToPoly_iff c (X - C α)).mpr hq₁_dvd_lin
    obtain ⟨Q, hQ⟩ := hf_dvd_mul
    have hXsub_ne : (X - C α : F[X]) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : F[X] ↦ p.coeff 1) h0
      simp at h1
    have hcp_ne : cp ≠ 0 :=
      fun h0 ↦ hc0 (TauCeti.codewordToPoly_injective (h0.trans (map_zero _).symm))
    have hmul_ne : (X - C α) * cp ≠ 0 := mul_ne_zero hXsub_ne hcp_ne
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hmul_ne (by rw [hQ, h0, mul_zero])
    have hQ_deg0 : Q.natDegree = 0 := by
      have hdeg_eq : (f * Q).natDegree = ((X - C α) * cp).natDegree := congrArg natDegree hQ.symm
      rw [natDegree_mul hf0 hQ_ne, natDegree_mul hXsub_ne hcp_ne] at hdeg_eq
      have hf_deg : f.natDegree = n := by
        dsimp [f]
        rw [← C_1, natDegree_X_pow_sub_C]
      have hlin_deg : (X - C α : F[X]).natDegree = 1 := natDegree_X_sub_C α
      have hcp_deg : cp.natDegree < n := TauCeti.natDegree_codewordToPoly_lt c
      omega
    have hQC := eq_C_of_natDegree_eq_zero hQ_deg0
    set β : F := Q.coeff 0
    have hβ0 : β ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQC, h0, map_zero])
    have hpoly_eq : (X - C α) * cp = C β * (X ^ n - 1) := by
      rw [hQ, hQC, mul_comm f (C β)]
    have h0_eq : α * c ⟨0, NeZero.pos n⟩ = β := by
      have hc0_eq := congrArg (fun p : F[X] ↦ p.coeff 0) hpoly_eq
      dsimp [cp] at hc0_eq
      rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul,
        TauCeti.coeff_codewordToPoly (v := c) ⟨0, NeZero.pos n⟩,
        mul_sub, mul_one, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C] at hc0_eq
      simp only [(NeZero.ne n).symm, ↓reduceIte, mul_zero, zero_sub, neg_inj,
        Fin.mk_zero'] at hc0_eq
      exact hc0_eq
    have hstep_eq : ∀ k : ℕ, ∀ hk1 : k + 1 < n,
        c ⟨k, Nat.lt_of_succ_lt hk1⟩ = α * c ⟨k + 1, hk1⟩ := by
      intro k hk1
      have hck := congrArg (fun p : F[X] ↦ p.coeff (k + 1)) hpoly_eq
      dsimp [cp] at hck
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
        TauCeti.coeff_codewordToPoly (v := c) ⟨k, Nat.lt_of_succ_lt hk1⟩,
        TauCeti.coeff_codewordToPoly (v := c) ⟨k + 1, hk1⟩,
        mul_sub, mul_one, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C] at hck
      simp only [Nat.ne_of_lt hk1, Nat.succ_ne_zero, ↓reduceIte, mul_zero, sub_zero,
        sub_eq_zero] at hck
      exact hck
    have hall_ne : ∀ k : ℕ, ∀ hk : k < n, c ⟨k, hk⟩ ≠ 0 := by
      intro k
      induction k with
      | zero =>
        intro hk hzero
        rw [show (⟨0, hk⟩ : Fin n) = ⟨0, NeZero.pos n⟩ from rfl, hzero, mul_zero] at h0_eq
        exact hβ0 h0_eq.symm
      | succ k ih =>
        intro hk1 hzero
        have hk : k < n := Nat.lt_of_succ_lt hk1
        have hprev := ih hk
        rw [hstep_eq k hk1, hzero, mul_zero] at hprev
        exact hprev rfl
    have hnorm_eq : hammingNorm c = n := by
      rw [hammingNorm, Finset.filter_true_of_mem (fun i _ ↦ hall_ne i.1 i.2),
        Finset.card_fin]
    omega
  have hq₁2 : 2 ≤ q₁.natDegree := by omega
  obtain ⟨p, hp_irr, hp_dvd_q₁, hp2⟩ :=
    exists_irred_deg_ge_two_of_atMostOneLinearFactor hq₁0 hq₁2 (hlin.of_dvd hq₁_dvd_h)
  have hp_dvd_h : p ∣ h := dvd_trans hp_dvd_q₁ hq₁_dvd_h
  have hle_p : p₀.natDegree ≤ p.natDegree := by
    rw [hp₀_eq]
    exact kappaDeg_le_of_dvd hp_irr hp_dvd_h hp2
  exact le_trans hle_p (natDegree_le_of_dvd hp_dvd_q₁ hq₁0)

/-- For a nonzero codeword `c` of Hamming weight `< n` in `cyclicCodeOfGenPoly n g` where
`g * h = X ^ n - 1`, `AtMostOneLinearFactor h`, and `HasIrredFactorDegGeTwo h`, any `m ≤ kappaDeg h`
shifts `fun r : Fin m ↦ (cyclicShiftAct^[r.1]) c` are `F`-linearly independent. -/
theorem linearIndependent_cyclicShifts_of_mem_cyclicCode {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n] {g h : F[X]} (hgh : g * h = X ^ n - 1)
    (hlin : AtMostOneLinearFactor h) (hirr : HasIrredFactorDegGeTwo h)
    {c : Fin n → F} (hc : c ∈ TauCeti.cyclicCodeOfGenPoly n g) (hc0 : c ≠ 0)
    (hcw : hammingNorm c < n) {m : ℕ} (hm : m ≤ kappaDeg h) :
    LinearIndependent F (fun r : Fin m ↦ (cyclicShiftAct^[r.1]) c) :=
  (linearIndependent_cyclicShifts_of_dvd c
    (le_trans hm (natDegree_div_gcd_ge_kappaDeg hgh hlin hirr hc hc0 hcw))).1

/-- Right-shift companion to `linearIndependent_cyclicShifts_of_mem_cyclicCode`: any
`m ≤ kappaDeg h` right cyclic shifts `fun r : Fin m ↦ (TauCeti.cyclicShift F n ^ r.1) c` are
`F`-linearly independent. -/
theorem linearIndependent_cyclicShift_pow_of_mem_cyclicCode {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n] {g h : F[X]} (hgh : g * h = X ^ n - 1)
    (hlin : AtMostOneLinearFactor h) (hirr : HasIrredFactorDegGeTwo h)
    {c : Fin n → F} (hc : c ∈ TauCeti.cyclicCodeOfGenPoly n g) (hc0 : c ≠ 0)
    (hcw : hammingNorm c < n) {m : ℕ} (hm : m ≤ kappaDeg h) :
    LinearIndependent F (fun r : Fin m ↦ (TauCeti.cyclicShift F n ^ r.1) c) :=
  (linearIndependent_cyclicShifts_of_dvd c
    (le_trans hm (natDegree_div_gcd_ge_kappaDeg hgh hlin hirr hc hc0 hcw))).2

end ParityCheckFactorCondition

end Papers.arxiv_2511_15207
