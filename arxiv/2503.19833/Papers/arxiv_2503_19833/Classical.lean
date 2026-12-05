module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franziskus Wiesnet, "Material
   Interpretation and Constructive Analysis of Maximal Ideals in $\mathbb{Z}[X]$",
   arXiv:2503.19833, https://arxiv.org/abs/2503.19833. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Classical Proof That Every Maximal Ideal of $\mathbb{Z}[X]$ Contains a Prime

Formalization of the classical proof that every maximal ideal of $\mathbb{Z}[X]$ contains a prime
number, following *Material Interpretation and Constructive Analysis of Maximal Ideals in
$\mathbb{Z}[X]$* (`arXiv:2503.19833`).

## Main declarations

- `Papers.arxiv_2503_19833.not_isField_of_isLocalization_away`: for any nonzero integer `d`, a
  localization `S` of `ℤ` away from `d` is not a field.
- `Papers.arxiv_2503_19833.not_isField_localization_away`: for any nonzero integer `d`,
  `Localization.Away d` is not a field.
- `Papers.arxiv_2503_19833.isField_of_isIntegral_extension`: if `A → B` is an injective integral
  ring extension and `B` is a field, then `A` is a field.
- `Papers.arxiv_2503_19833.isIntegral_of_adjoin_singleton_eq_top`: if `B` is generated as an
  `A`-algebra by a single integral element, then `B` is integral over `A`.
- `Papers.arxiv_2503_19833.exists_prime_mem_of_isMaximal`: every maximal ideal `M` of `ℤ[X]`
  contains a prime number `p`.

## Source correspondence

- `Lem:NotField`: `not_isField_of_isLocalization_away`, `not_isField_localization_away`.
- `Lem:IntField`: `isField_of_isIntegral_extension`.
- `Lem:IntExt`: `isIntegral_of_adjoin_singleton_eq_top`.
- `Thm:Class`: `exists_prime_mem_of_isMaximal`.
-/

@[expose] public section

namespace Papers.arxiv_2503_19833

open Polynomial

/-- For any nonzero integer `d`, a localization `S` of `ℤ` away from `d` is not a field. -/
theorem not_isField_of_isLocalization_away (d : ℤ) (hd : d ≠ 0) (S : Type*)
    [CommRing S] [Algebra ℤ S] [IsLocalization.Away d S] : ¬ IsField S := by
  intro hS
  let q : ℕ := (d.natAbs.factorial + 1).minFac
  have hq : Nat.Prime q :=
    Nat.minFac_prime (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos d.natAbs)))
  have hq_ndvd : ¬ ((q : ℤ) ∣ d) := by
    intro hqdvd
    have hq_abs : q ∣ d.natAbs := Int.natAbs_dvd_natAbs.mpr hqdvd
    have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    have hq_le : q ≤ d.natAbs := Nat.le_of_dvd hd_pos hq_abs
    have hq_fac : q ∣ d.natAbs.factorial := Nat.dvd_factorial hq.pos hq_le
    have hq_succ : q ∣ d.natAbs.factorial + 1 := Nat.minFac_dvd _
    exact hq.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hq_fac).mp hq_succ))
  have hqS : (q : S) ≠ 0 := by
    intro hq0
    have hmap : algebraMap ℤ S (q : ℤ) = algebraMap ℤ S 0 := by
      simpa using hq0
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq d hmap
    rw [mul_zero, mul_eq_zero] at hk
    rcases hk with hdk | hqz
    · exact pow_ne_zero k hd hdk
    · exact hq.ne_zero (Int.ofNat.inj hqz)
  obtain ⟨y, hy⟩ := hS.mul_inv_cancel hqS
  obtain ⟨n, a, hyn⟩ := IsLocalization.Away.surj d y
  have heq : algebraMap ℤ S (d ^ n) = algebraMap ℤ S ((q : ℤ) * a) := by
    calc
      algebraMap ℤ S (d ^ n)
          = 1 * (algebraMap ℤ S d) ^ n := by rw [map_pow, one_mul]
      _ = ((q : S) * y) * (algebraMap ℤ S d) ^ n := by rw [hy]
      _ = (q : S) * (y * (algebraMap ℤ S d) ^ n) := by rw [mul_assoc]
      _ = algebraMap ℤ S (q : ℤ) * algebraMap ℤ S a := by
          rw [hyn, map_natCast]
      _ = algebraMap ℤ S ((q : ℤ) * a) := by rw [← map_mul]
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq d heq
  have hdvd : (q : ℤ) ∣ d ^ (k + n) := by
    refine ⟨d ^ k * a, ?_⟩
    calc
      d ^ (k + n) = d ^ k * d ^ n := pow_add d k n
      _ = d ^ k * ((q : ℤ) * a) := hk
      _ = (q : ℤ) * (d ^ k * a) := by ring
  exact hq_ndvd ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hdvd)

/-- For any nonzero integer `d`, `Localization.Away d` is not a field. -/
theorem not_isField_localization_away (d : ℤ) (hd : d ≠ 0) :
    ¬ IsField (Localization.Away d) :=
  not_isField_of_isLocalization_away d hd (Localization.Away d)

/-- If `A → B` is an injective integral ring extension and `B` is a field, then `A` is a
field. -/
theorem isField_of_isIntegral_extension {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (hinj : Function.Injective (algebraMap A B)) [Algebra.IsIntegral A B] (hB : IsField B) :
    IsField A where
  exists_pair_ne := by
    have hnt : Nontrivial B := hB.nontrivial
    refine ⟨0, 1, fun h01 ↦ ?_⟩
    exact zero_ne_one' B (by simpa only [map_zero, map_one] using congr_arg (algebraMap A B) h01)
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := by
    have hnt : Nontrivial B := hB.nontrivial
    have hxB : algebraMap A B x ≠ 0 := by
      intro h0
      exact hx (hinj (h0.trans (map_zero (algebraMap A B)).symm))
    obtain ⟨y, hxy⟩ := hB.mul_inv_cancel hxB
    have hyx : y * algebraMap A B x = 1 := (hB.mul_comm _ _).trans hxy
    obtain ⟨p, hp, hpy⟩ := Algebra.IsIntegral.isIntegral (R := A) y
    set n := p.natDegree
    have hn : 0 < n := by
      by_contra hn0
      have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos hn0
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hdeg0
      rw [hp1, Polynomial.eval₂_one] at hpy
      exact one_ne_zero' B hpy
    have hsum : y ^ n + ∑ i ∈ Finset.range n, algebraMap A B (p.coeff i) * y ^ i = 0 := by
      have hpy' := hpy
      conv_lhs at hpy' => rw [hp.as_sum]
      simpa only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C] using hpy'
    have hlead : y ^ n * (algebraMap A B x) ^ (n - 1) = y := by
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      calc
        y ^ n * (algebraMap A B x) ^ (n - 1)
            = y ^ (n - 1 + 1) * (algebraMap A B x) ^ (n - 1) := by rw [hn1]
        _ = (y * y ^ (n - 1)) * (algebraMap A B x) ^ (n - 1) := by rw [pow_succ']
        _ = y * (y * algebraMap A B x) ^ (n - 1) := by rw [mul_assoc, ← mul_pow]
        _ = y * 1 ^ (n - 1) := by rw [hyx]
        _ = y := by rw [one_pow, mul_one]
    have htail :
        (∑ i ∈ Finset.range n, algebraMap A B (p.coeff i) * y ^ i) *
            (algebraMap A B x) ^ (n - 1) =
          algebraMap A B (∑ i ∈ Finset.range n, p.coeff i * x ^ (n - 1 - i)) := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i < n := Finset.mem_range.mp hi
      have hle : i ≤ n - 1 := Nat.le_pred_of_lt hin
      have hpow : (algebraMap A B x) ^ (n - 1) =
          (algebraMap A B x) ^ i * (algebraMap A B x) ^ (n - 1 - i) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      calc
        algebraMap A B (p.coeff i) * y ^ i * (algebraMap A B x) ^ (n - 1)
            = algebraMap A B (p.coeff i) * (y * algebraMap A B x) ^ i *
                (algebraMap A B x) ^ (n - 1 - i) := by
              rw [hpow, mul_pow]
              ring
        _ = algebraMap A B (p.coeff i) * 1 ^ i * (algebraMap A B x) ^ (n - 1 - i) := by
              rw [hyx]
        _ = algebraMap A B (p.coeff i * x ^ (n - 1 - i)) := by
              rw [one_pow, mul_one, map_mul, map_pow]
    let a : A := - ∑ i ∈ Finset.range n, p.coeff i * x ^ (n - 1 - i)
    have haB : algebraMap A B a = y := by
      have h0 : y + algebraMap A B (∑ i ∈ Finset.range n, p.coeff i * x ^ (n - 1 - i)) = 0 := by
        calc
          y + algebraMap A B (∑ i ∈ Finset.range n, p.coeff i * x ^ (n - 1 - i))
              = (y ^ n + ∑ i ∈ Finset.range n, algebraMap A B (p.coeff i) * y ^ i) *
                  (algebraMap A B x) ^ (n - 1) := by
                rw [add_mul, hlead, htail]
          _ = 0 * (algebraMap A B x) ^ (n - 1) := by rw [hsum]
          _ = 0 := zero_mul _
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left h0).symm
    refine ⟨a, hinj ?_⟩
    rw [map_mul, haB, hxy, map_one]

/-- If `B` is generated as an `A`-algebra by a single integral element `x`, then `B` is an
integral `A`-algebra. -/
theorem isIntegral_of_adjoin_singleton_eq_top {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {x : B} (hgen : Algebra.adjoin A ({x} : Set B) = ⊤) (hx : IsIntegral A x) :
    Algebra.IsIntegral A B :=
  ⟨fun z ↦ IsIntegral.of_mem_of_fg (Algebra.adjoin A ({x} : Set B)) hx.fg_adjoin_singleton z
    (hgen ▸ Algebra.mem_top)⟩

/-- Every maximal ideal of `ℤ[X]` contains a prime number. -/
theorem exists_prime_mem_of_isMaximal (M : Ideal ℤ[X]) (hM : M.IsMaximal) :
    ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ[X]) ∈ M := by
  have hex_nonconst : ∃ f : ℤ[X], f ∈ M ∧ 0 < f.natDegree := by
    by_cases hX : (X : ℤ[X]) ∈ M
    · exact ⟨X, hX, by simp⟩
    · obtain ⟨g, i, hiM, hgi⟩ := hM.exists_inv hX
      refine ⟨g * X - 1, ?_, ?_⟩
      · have hsub : g * X - 1 = -i := by rw [← hgi]; ring
        rw [hsub]
        exact M.neg_mem hiM
      · have hg0 : g ≠ 0 := by
          rintro rfl
          rw [zero_mul, zero_add] at hgi
          exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (hgi ▸ hiM))
        have hlt : (1 : ℤ[X]).natDegree < (g * X).natDegree := by
          rw [Polynomial.natDegree_one, Polynomial.natDegree_mul_X hg0]
          exact Nat.succ_pos _
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
          Polynomial.natDegree_mul_X hg0]
        exact Nat.succ_pos _
  obtain ⟨f, hfM, hfdeg⟩ := hex_nonconst
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hfdeg
  set d : ℤ := f.leadingCoeff
  have hd : d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  by_contra hno
  push Not at hno
  have hinjZ : Function.Injective (algebraMap ℤ (ℤ[X] ⧸ M)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hzM : (z : ℤ[X]) ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa using hz
    by_contra hz0
    have haux : ∀ n : ℕ, 0 < n → ∀ w : ℤ, w.natAbs = n → (w : ℤ[X]) ∈ M → False := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hnpos w hwn hwM
        by_cases hn1 : n = 1
        · subst hn1
          rcases Int.natAbs_eq_iff.mp hwn with rfl | rfl
          · exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by simpa using hwM))
          · have h1M : (1 : ℤ[X]) ∈ M := by
              simpa using M.neg_mem hwM
            exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
        · have hn2 : 2 ≤ n := by omega
          set p : ℕ := n.minFac
          have hp : Nat.Prime p := Nat.minFac_prime (by omega)
          have hpdvd : p ∣ n := Nat.minFac_dvd n
          have hpdvdw : (p : ℤ) ∣ w := Int.ofNat_dvd_left.mpr (hwn ▸ hpdvd)
          obtain ⟨k, rfl⟩ := hpdvdw
          have hkabs : k.natAbs = n / p := by
            have habs : p * k.natAbs = n := by
              simpa [Int.natAbs_mul] using hwn
            exact Nat.eq_div_of_mul_eq_right hp.ne_zero habs
          have hkpos : 0 < k.natAbs := by
            rw [hkabs]
            exact Nat.div_pos (Nat.le_of_dvd hnpos hpdvd) hp.pos
          have hklt : k.natAbs < n := by
            rw [hkabs]
            exact Nat.div_lt_self hnpos hp.one_lt
          have hmulM : (p : ℤ[X]) * (k : ℤ[X]) ∈ M := by
            simpa [Int.cast_mul] using hwM
          rcases hM.isPrime.mem_or_mem hmulM with hpM | hkM
          · exact hno p hp hpM
          · exact ih k.natAbs hklt hkpos k rfl hkM
    exact haux z.natAbs (Int.natAbs_pos.mpr hz0) z rfl hzM
  let _ : Field (ℤ[X] ⧸ M) := Ideal.Quotient.field M
  have hQ : IsField (ℤ[X] ⧸ M) := Field.toIsField (ℤ[X] ⧸ M)
  have hdQ : IsUnit (algebraMap ℤ (ℤ[X] ⧸ M) d) := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hd ?_
    exact hinjZ (h0.trans (map_zero (algebraMap ℤ (ℤ[X] ⧸ M))).symm)
  set S := Localization.Away d
  let φ : S →+* ℤ[X] ⧸ M := IsLocalization.Away.lift d hdQ
  let _ : Algebra S (ℤ[X] ⧸ M) := φ.toAlgebra
  have hlift : ∀ z : ℤ,
      algebraMap S (ℤ[X] ⧸ M) (algebraMap ℤ S z) = algebraMap ℤ (ℤ[X] ⧸ M) z :=
    IsLocalization.Away.lift_eq d hdQ
  have hinjSQ : Function.Injective (algebraMap S (ℤ[X] ⧸ M)) := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨n, a, hsn⟩ := IsLocalization.Away.surj d s
    have ha0 : algebraMap ℤ (ℤ[X] ⧸ M) a = 0 := by
      calc
        algebraMap ℤ (ℤ[X] ⧸ M) a
            = algebraMap S (ℤ[X] ⧸ M) (algebraMap ℤ S a) := (hlift a).symm
        _ = algebraMap S (ℤ[X] ⧸ M) (s * algebraMap ℤ S d ^ n) := by rw [hsn]
        _ = algebraMap S (ℤ[X] ⧸ M) s *
              algebraMap S (ℤ[X] ⧸ M) (algebraMap ℤ S d ^ n) := map_mul _ _ _
        _ = 0 := by rw [hs, zero_mul]
    have ha : a = 0 := hinjZ (ha0.trans (map_zero _).symm)
    rw [ha, map_zero] at hsn
    exact (IsLocalization.Away.algebraMap_pow_isUnit d n).mul_left_eq_zero.mp hsn
  set x : ℤ[X] ⧸ M := Ideal.Quotient.mk M X
  have hgen : Algebra.adjoin S ({x} : Set (ℤ[X] ⧸ M)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine Polynomial.induction_on'
      (motive := fun p ↦ Ideal.Quotient.mk M p ∈ Algebra.adjoin S {x}) p ?_ ?_
    · intro p₁ p₂ hp₁ hp₂
      rw [map_add]
      exact Subalgebra.add_mem _ hp₁ hp₂
    · intro n a
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hm : Ideal.Quotient.mk M (Polynomial.C a * X ^ n) =
          algebraMap S (ℤ[X] ⧸ M) (algebraMap ℤ S a) * x ^ n := by
        rw [map_mul, map_pow, hlift]
        simp [x]
      rw [hm]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _)
  set dInv : S := IsLocalization.Away.invSelf d
  set P : S[X] := Polynomial.C dInv * f.map (algebraMap ℤ S)
  have hP_monic : P.Monic := by
    have hNontrivS : Nontrivial S :=
      ⟨⟨0, 1, fun h01 ↦ zero_ne_one' (ℤ[X] ⧸ M)
        (by simpa only [map_zero, map_one] using congr_arg (algebraMap S (ℤ[X] ⧸ M)) h01)⟩⟩
    have hdecomp : f = f.eraseLead + Polynomial.C d * X ^ f.natDegree :=
      (Polynomial.eraseLead_add_C_mul_X_pow f).symm
    have hPeq : P = Polynomial.C dInv * (f.eraseLead).map (algebraMap ℤ S) +
        X ^ f.natDegree := by
      calc
        P = Polynomial.C dInv *
              ((f.eraseLead + Polynomial.C d * X ^ f.natDegree).map (algebraMap ℤ S)) := by
            rw [← hdecomp]
        _ = Polynomial.C dInv * (f.eraseLead).map (algebraMap ℤ S) +
              Polynomial.C (dInv * algebraMap ℤ S d) * X ^ f.natDegree := by
            rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
              Polynomial.map_X, mul_add, ← mul_assoc, ← Polynomial.C_mul]
        _ = Polynomial.C dInv * (f.eraseLead).map (algebraMap ℤ S) + X ^ f.natDegree := by
            rw [mul_comm dInv (algebraMap ℤ S d), IsLocalization.Away.mul_invSelf d,
              Polynomial.C_1, one_mul]
    have hdeg_lt : (Polynomial.C dInv * (f.eraseLead).map (algebraMap ℤ S)).degree <
        (X ^ f.natDegree : S[X]).degree := by
      calc
        (Polynomial.C dInv * (f.eraseLead).map (algebraMap ℤ S)).degree
            ≤ (Polynomial.C dInv).degree +
                ((f.eraseLead).map (algebraMap ℤ S)).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (f.eraseLead).degree :=
            add_le_add Polynomial.degree_C_le Polynomial.degree_map_le
        _ = (f.eraseLead).degree := zero_add _
        _ < f.degree := Polynomial.degree_eraseLead_lt hf0
        _ = (f.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hf0
        _ = (X ^ f.natDegree : S[X]).degree := (Polynomial.degree_X_pow f.natDegree).symm
    rw [Polynomial.Monic, hPeq, Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt,
      Polynomial.leadingCoeff_X_pow]
  have hP_eval : Polynomial.eval₂ (algebraMap S (ℤ[X] ⧸ M)) x P = 0 := by
    have hcomp : (algebraMap S (ℤ[X] ⧸ M)).comp (algebraMap ℤ S) =
        (Ideal.Quotient.mk M).comp (algebraMap ℤ ℤ[X]) := by
      ext z
      rw [RingHom.comp_apply, hlift, RingHom.comp_apply]
      simp
    calc
      Polynomial.eval₂ (algebraMap S (ℤ[X] ⧸ M)) x P
          = algebraMap S (ℤ[X] ⧸ M) dInv *
              Polynomial.eval₂ (algebraMap S (ℤ[X] ⧸ M)) x (f.map (algebraMap ℤ S)) := by
            rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      _ = algebraMap S (ℤ[X] ⧸ M) dInv *
            Polynomial.eval₂ ((algebraMap S (ℤ[X] ⧸ M)).comp (algebraMap ℤ S)) x f := by
            rw [Polynomial.eval₂_map]
      _ = algebraMap S (ℤ[X] ⧸ M) dInv *
            Polynomial.eval₂ ((Ideal.Quotient.mk M).comp (algebraMap ℤ ℤ[X]))
              (Ideal.Quotient.mk M X) f := by
            rw [hcomp]
      _ = algebraMap S (ℤ[X] ⧸ M) dInv *
            Ideal.Quotient.mk M (Polynomial.eval₂ (algebraMap ℤ ℤ[X]) X f) := by
            rw [← Polynomial.hom_eval₂]
      _ = algebraMap S (ℤ[X] ⧸ M) dInv * Ideal.Quotient.mk M f := by
            simp
      _ = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hfM, mul_zero]
  have hx : IsIntegral S x := ⟨P, hP_monic, hP_eval⟩
  have hint : Algebra.IsIntegral S (ℤ[X] ⧸ M) :=
    isIntegral_of_adjoin_singleton_eq_top hgen hx
  have hS : IsField S := isField_of_isIntegral_extension hinjSQ hQ
  exact not_isField_of_isLocalization_away d hd S hS

end Papers.arxiv_2503_19833
