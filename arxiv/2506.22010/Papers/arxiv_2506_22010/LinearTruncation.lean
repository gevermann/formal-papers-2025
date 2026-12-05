module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22010.Truncation
public import PaperLib.Combinatorics.Matroid.Representable
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import Mathlib.RingTheory.AdjoinRoot

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Polynomial-Time Linear Truncation of Binary Matroids

This module constructs an explicit, deterministic, polynomial-time linear representation of the
`s`-truncation of any binary matroid `M = M[A]` (`A ∈ 𝔽₂^{d × m}`) over the binary extension field
`𝔽_{2^w}` where `w = 2 · 3^t ≥ d` and `w ≤ 6d + 2`, using the irreducible cyclotomic trinomial
`f_t(X) = X^{2·3^t} + X^{3^t} + 1 ∈ 𝔽₂[X]` and the `s × m` Moore matrix `M_{i,e} = x_e^{2^i}`.

This deterministic linear truncation is used in the proof of Proposition 1 (`prop:hardtodecide`) of
Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle, *Fault-Tolerant Matroid
Bases* (`arXiv:2506.22010`), eliminating any need for randomness or axiomatized derandomization
(Marx / Lokshtanov–Misra–Panolan–Saurabh) when reducing `Rank h-Reduction` on binary matroids to
`Fault-Tolerant Matroid Basis` existence on linear matroids.

## Main definitions

- `cyclotomicTrinomial`: the binary polynomial `X ^ (2 * 3 ^ t) + X ^ (3 ^ t) + 1 ∈ (ZMod 2)[X]`.
- `BinaryExtField`: the finite extension field `AdjoinRoot (cyclotomicTrinomial t) ≅ 𝔽_{2^{2·3^t}}`.
- `truncHalf`, `cyclotomicModBits`: deterministic unary degree `h = 3^t` (`d ≤ 2h ≤ 6d + 2`) and
  coefficient-list encoding of `cyclotomicTrinomial t`.
- `truncateBinaryCols`: polynomial-time algorithm computing the `s × m` Moore matrix coordinates in
  the power basis of `BinaryExtField t` via `Cslib.BinaryField.powerMulTable` and repeated squaring.

## Main results

- `irreducible_cyclotomicTrinomial`: `Irreducible (cyclotomicTrinomial t)` for every `t : ℕ`.
- `moore_linearIndependent`: the Moore matrix of `q ≤ s` elements of a char-`2` field that are
  `𝔽₂`-linearly independent has `K`-linearly independent columns.
- `vectorMatroid_truncateBinaryCols`: the vector matroid over `BinaryExtField t` of
  `truncateBinaryCols d s cols` equals `truncateMatroid` of the binary vector matroid of `cols`.
- `computableInPolyTime_truncateBinaryCols`: deterministic polynomial-time computability of
  `truncateBinaryCols`.
-/

public section

open Polynomial Finset Cslib.BinaryField Cslib.BitString Turing.MultiTapeTM
open scoped Matroid

namespace Papers.arxiv_2506_22010

section LinearTruncation

/-! ### Explicit Irreducible Cyclotomic Trinomials over `ZMod 2` -/

/-- The `3^{t+1}`-st cyclotomic trinomial `X ^ (2 * 3 ^ t) + X ^ (3 ^ t) + 1` over `ZMod 2`. -/
@[expose] noncomputable def cyclotomicTrinomial (t : ℕ) : Polynomial (ZMod 2) :=
  X ^ (2 * 3 ^ t) + X ^ (3 ^ t) + 1

/-- Leading degree of `cyclotomicTrinomial t` is `2 * 3 ^ t`. -/
theorem natDegree_cyclotomicTrinomial (t : ℕ) :
    (cyclotomicTrinomial t).natDegree = 2 * 3 ^ t := by
  have hpos : 0 < 3 ^ t := by positivity
  have hlt1 : (1 : Polynomial (ZMod 2)).natDegree <
      (X ^ (3 ^ t) : Polynomial (ZMod 2)).natDegree := by
    rw [natDegree_one, natDegree_X_pow]; exact hpos
  have hdeg_lo : (X ^ (3 ^ t) + 1 : Polynomial (ZMod 2)).natDegree = 3 ^ t := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt1, natDegree_X_pow]
  have hlt2 : (X ^ (3 ^ t) + 1 : Polynomial (ZMod 2)).natDegree <
      (X ^ (2 * 3 ^ t) : Polynomial (ZMod 2)).natDegree := by
    rw [hdeg_lo, natDegree_X_pow]; omega
  rw [cyclotomicTrinomial, add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt2, natDegree_X_pow]

/-- `cyclotomicTrinomial t` is monic. -/
theorem monic_cyclotomicTrinomial (t : ℕ) : (cyclotomicTrinomial t).Monic := by
  have hpos : 0 < 3 ^ t := by positivity
  have hlt1 : (1 : Polynomial (ZMod 2)).natDegree <
      (X ^ (3 ^ t) : Polynomial (ZMod 2)).natDegree := by
    rw [natDegree_one, natDegree_X_pow]; exact hpos
  have hdeg_lo : (X ^ (3 ^ t) + 1 : Polynomial (ZMod 2)).natDegree = 3 ^ t := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt1, natDegree_X_pow]
  have hlt2 : (X ^ (3 ^ t) + 1 : Polynomial (ZMod 2)).degree <
      (X ^ (2 * 3 ^ t) : Polynomial (ZMod 2)).degree := by
    have hne : (X ^ (3 ^ t) + 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h; have := congrArg natDegree h; rw [hdeg_lo, natDegree_zero] at this; omega
    rw [degree_eq_natDegree hne, hdeg_lo, degree_X_pow]
    exact_mod_cast (by omega : 3 ^ t < 2 * 3 ^ t)
  rw [cyclotomicTrinomial, add_assoc]
  exact (monic_X_pow (2 * 3 ^ t)).add_of_left hlt2

/-- Lifting-the-exponent identity for `2` modulo powers of `3`:
`2 ^ (2 * 3 ^ t) = 1 + 3 ^ (t + 1) * c` with `3 ∤ c`. -/
private theorem two_pow_two_mul_three_pow (t : ℕ) :
    ∃ c : ℕ, c % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ t) = 1 + 3 ^ (t + 1) * c := by
  induction t with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ t ih =>
    obtain ⟨c, hc3, heq⟩ := ih
    refine ⟨c + 3 ^ (t + 1) * c * c + 3 ^ (2 * t + 1) * c * c * c, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := dvd_pow_self 3 (Nat.succ_ne_zero t)
      obtain ⟨b, hb⟩ := dvd_pow_self 3 (Nat.succ_ne_zero (2 * t))
      rw [ha, hb]
      have h1 : (3 * a) * c * c = 3 * (a * c * c) := by ring
      have h2 : (3 * b) * c * c * c = 3 * (b * c * c * c) := by ring
      rw [h1, h2]
      omega
    · have hpow : 2 * 3 ^ (t + 1) = (2 * 3 ^ t) * 3 := by ring
      rw [hpow, pow_mul, heq]
      have h3a : 3 ^ (t + 2) = 3 * 3 ^ (t + 1) := by ring
      have h3b : 3 ^ (2 * t + 1) * 3 ^ (t + 2) = (3 ^ (t + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      have h3c : 3 ^ (t + 1) * 3 ^ (t + 2) = 3 * (3 ^ (t + 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul, ← pow_succ']; congr 1; omega
      calc (1 + 3 ^ (t + 1) * c) ^ 3
          = 1 + 3 * 3 ^ (t + 1) * c + 3 * (3 ^ (t + 1)) ^ 2 * c * c +
              (3 ^ (t + 1)) ^ 3 * c * c * c := by ring
        _ = 1 + 3 ^ (t + 2) * c + 3 ^ (t + 1) * 3 ^ (t + 2) * c * c +
              3 ^ (2 * t + 1) * 3 ^ (t + 2) * c * c * c := by rw [← h3a, ← h3c, ← h3b]
        _ = 1 + 3 ^ (t + 2) * (c + 3 ^ (t + 1) * c * c + 3 ^ (2 * t + 1) * c * c * c) := by ring

/-- Helper: `2 ^ (3 ^ t) % 3 = 2` for every `t : ℕ`. -/
private theorem two_pow_three_pow_mod_three (t : ℕ) : 2 ^ (3 ^ t) % 3 = 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hpow : 3 ^ (t + 1) = 3 ^ t * 3 := by ring
    rw [hpow, pow_mul, Nat.pow_mod, ih]

/-- No positive exponent `k < 2 * 3 ^ t` has `3 ^ (t + 1) ∣ 2 ^ k - 1` (so `2` is a primitive root
modulo `3 ^ (t + 1)`). -/
private theorem not_three_pow_dvd_two_pow_sub_one {t k : ℕ} (hk0 : 0 < k) (hk : k < 2 * 3 ^ t) :
    ¬ (3 ^ (t + 1) ∣ 2 ^ k - 1) := by
  intro hdvd
  set N := 3 ^ (t + 1)
  have hNpos : 0 < N := by positivity
  have h1 : (2 : ZMod N) ^ k = 1 := by
    obtain ⟨q, hq⟩ := hdvd
    have h2pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hnat : 2 ^ k = 1 + N * q := by omega
    have hz : ((2 ^ k : ℕ) : ZMod N) = ((1 + N * q : ℕ) : ZMod N) := congrArg Nat.cast hnat
    simpa [ZMod.natCast_self] using hz
  have h2 : (2 : ZMod N) ^ (2 * 3 ^ t) = 1 := by
    obtain ⟨c, _, hc⟩ := two_pow_two_mul_three_pow t
    have hz : ((2 ^ (2 * 3 ^ t) : ℕ) : ZMod N) = ((1 + N * c : ℕ) : ZMod N) :=
      congrArg Nat.cast hc
    simpa [ZMod.natCast_self] using hz
  set g := Nat.gcd k (2 * 3 ^ t)
  have hg_dvd_full : g ∣ 2 * 3 ^ t := Nat.gcd_dvd_right k (2 * 3 ^ t)
  have hg_le : g ≤ k := Nat.gcd_le_left (2 * 3 ^ t) hk0
  have hg_lt : g < 2 * 3 ^ t := lt_of_le_of_lt hg_le hk
  have hord_dvd_g : orderOf (2 : ZMod N) ∣ g :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  have hg_pow : (2 : ZMod N) ^ g = 1 := by
    obtain ⟨r, hr⟩ := hord_dvd_g
    rw [hr, pow_mul, pow_orderOf_eq_one, one_pow]
  by_cases h2g : 2 ∣ g
  · obtain ⟨g', hg'⟩ := h2g
    rw [hg'] at hg_dvd_full hg_lt hg_pow
    have hg'_dvd : g' ∣ 3 ^ t := by
      rcases hg_dvd_full with ⟨q, hq⟩
      have hmul : 2 * 3 ^ t = 2 * (g' * q) := by linarith
      exact ⟨q, by omega⟩
    have hg'_lt : g' < 3 ^ t := by omega
    obtain ⟨e, he_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hg'_dvd
    have he_lt : e < t := by
      by_contra hge
      have hle : t ≤ e := Nat.le_of_not_lt hge
      have := Nat.pow_le_pow_right (by omega : 0 < 3) hle
      omega
    cases t with
    | zero => omega
    | succ t' =>
      have hdiv_prev : 2 * 3 ^ e ∣ 2 * 3 ^ t' :=
        mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (Nat.le_of_lt_succ he_lt))
      obtain ⟨r, hr⟩ := hdiv_prev
      have hprev : (2 : ZMod N) ^ (2 * 3 ^ t') = 1 := by
        rw [hr, pow_mul, hg_pow, one_pow]
      obtain ⟨c, hc3, hc_eq⟩ := two_pow_two_mul_three_pow t'
      have hcast : ((1 + 3 ^ (t' + 1) * c : ℕ) : ZMod N) = (1 : ZMod N) := by
        rw [← hc_eq]; simpa using hprev
      have hzero : ((3 ^ (t' + 1) * c : ℕ) : ZMod N) = 0 := by
        push_cast at hcast
        exact add_left_cancel (by simpa using hcast : (1 : ZMod N) + _ = 1 + 0)
      have hNdvd : N ∣ 3 ^ (t' + 1) * c := (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have h3dvd : 3 ∣ c := by
        obtain ⟨q, hq⟩ := hNdvd
        have hNeq : N = 3 ^ (t' + 1) * 3 := by simp only [N]; ring
        rw [hNeq] at hq
        have hpos3 : 0 < 3 ^ (t' + 1) := by positivity
        exact ⟨q, by nlinarith⟩
      exact hc3 (Nat.mod_eq_zero_of_dvd h3dvd)
  · have hg_dvd_3 : g ∣ 3 ^ t := by
      have hcop : Nat.Coprime g 2 := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h2g |>.symm
      exact hcop.dvd_of_dvd_mul_left hg_dvd_full
    obtain ⟨r, hr⟩ := hg_dvd_3
    have hodd : (2 : ZMod N) ^ (3 ^ t) = 1 := by
      rw [hr, pow_mul, hg_pow, one_pow]
    have hsub : 1 ≤ 2 ^ (3 ^ t) := Nat.one_le_pow _ 2 (by omega)
    have hcast : ((2 ^ (3 ^ t) - 1 : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hodd, sub_self]
    have hNdvd : N ∣ 2 ^ (3 ^ t) - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have h3dvd : 3 ∣ 2 ^ (3 ^ t) - 1 := (dvd_pow_self 3 (Nat.succ_ne_zero t)).trans hNdvd
    have hmod := two_pow_three_pow_mod_three t
    omega

/-- **Irreducibility of `cyclotomicTrinomial t`**: `X ^ (2 * 3 ^ t) + X ^ (3 ^ t) + 1` is
irreducible over `ZMod 2` for every `t : ℕ`. -/
theorem irreducible_cyclotomicTrinomial (t : ℕ) : Irreducible (cyclotomicTrinomial t) := by
  set f := cyclotomicTrinomial t
  have hf_deg : f.natDegree = 2 * 3 ^ t := natDegree_cyclotomicTrinomial t
  have hf_monic : f.Monic := monic_cyclotomicTrinomial t
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have h3pos : 0 < 3 ^ t := by positivity
  have hf_nu : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff]
  refine ⟨hf_nu, fun p q hpq ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hp_nu, hq_nu⟩ := hboth
  have hp_ne : p ≠ 0 := fun h ↦ hf_ne (by simp [hpq, h])
  have hq_ne : q ≠ 0 := fun h ↦ hf_ne (by simp [hpq, h])
  have hp_pos : 0 < p.natDegree := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hp_nu hp_ne
    exact hp_nu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hp_ne)))
  have hq_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hq_nu hq_ne
    exact hq_nu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hq_ne)))
  have hp_lt : p.natDegree < 2 * 3 ^ t := by
    have hsum := Polynomial.natDegree_mul hp_ne hq_ne
    rw [← hpq, hf_deg] at hsum
    omega
  obtain ⟨g, hg_irr, hg_dvd_p⟩ := WfDvdMonoid.exists_irreducible_factor hp_nu hp_ne
  have hg_ne : g ≠ 0 := hg_irr.ne_zero
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hgu := hg_irr.1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hgu hg_ne
    exact hgu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hg_ne)))
  have hg_lt : g.natDegree < 2 * 3 ^ t :=
    lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hg_dvd_p hp_ne) hp_lt
  have hg_dvd_f : g ∣ f := hg_dvd_p.trans ⟨q, hpq⟩
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hg_ne
  have : Fintype K := Fintype.ofEquiv (Fin g.natDegree → ZMod 2)
    (pb.basis.equivFun.toEquiv.symm.trans (Equiv.refl _))
  have hcardK : Fintype.card K = 2 ^ g.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv]
    simp [pb, AdjoinRoot.powerBasis_dim]
  let α : K := AdjoinRoot.root g
  have hα_f : aeval α f = 0 := by
    obtain ⟨r, hr⟩ := hg_dvd_f
    rw [hr, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hα_eq : α ^ (2 * 3 ^ t) + α ^ (3 ^ t) + 1 = 0 := by
    simpa [f, cyclotomicTrinomial] using hα_f
  have hα_pow_succ : α ^ (3 ^ (t + 1)) = 1 := by
    have hmul : (α ^ (3 ^ t) - 1) * (α ^ (2 * 3 ^ t) + α ^ (3 ^ t) + 1) = 0 := by
      rw [hα_eq, mul_zero]
    have hpow : α ^ (3 ^ (t + 1)) = α ^ (3 ^ t) * α ^ (2 * 3 ^ t) := by
      rw [← pow_add]; congr 1; ring
    have hpow2 : α ^ (2 * 3 ^ t) = α ^ (3 ^ t) * α ^ (3 ^ t) := by
      rw [← pow_add]; congr 1; ring
    linear_combination hmul + hpow - α ^ (3 ^ t) * hpow2
  have hα_pow_ne : α ^ (3 ^ t) ≠ 1 := by
    intro h1
    have h2 : α ^ (2 * 3 ^ t) = 1 := by
      rw [show 2 * 3 ^ t = 3 ^ t * 2 by ring, pow_mul, h1, one_pow]
    rw [h1, h2] at hα_eq
    have hchar : (1 : K) + 1 = 0 := by
      have h2z : ((2 : ℕ) : K) = 0 := by
        rw [← map_natCast (algebraMap (ZMod 2) K), show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using h2z
    have : (1 : K) = 0 := by linear_combination hα_eq - hchar
    exact one_ne_zero this
  have hord_dvd : orderOf α ∣ 3 ^ (t + 1) := orderOf_dvd_of_pow_eq_one hα_pow_succ
  have hord_ndvd : ¬ (orderOf α ∣ 3 ^ t) := fun h ↦ by
    obtain ⟨r, hr⟩ := h
    exact hα_pow_ne (by rw [hr, pow_mul, pow_orderOf_eq_one, one_pow])
  have hord_eq : orderOf α = 3 ^ (t + 1) := by
    obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hord_dvd
    have he_eq' : e = t + 1 := by
      by_contra hne
      exact hord_ndvd (he_eq ▸ Nat.pow_dvd_pow 3 (by omega))
    rw [he_eq, he_eq']
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have : (0 : K) ^ (3 ^ (t + 1)) = 1 := h0 ▸ hα_pow_succ
    rw [zero_pow (by positivity)] at this
    exact zero_ne_one this
  have hfermat : α ^ (2 ^ g.natDegree - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one α hα_ne
    rwa [hcardK] at h
  have hdvd : 3 ^ (t + 1) ∣ 2 ^ g.natDegree - 1 :=
    hord_eq ▸ orderOf_dvd_of_pow_eq_one hfermat
  exact not_three_pow_dvd_two_pow_sub_one hg_pos hg_lt hdvd

/-! ### The Explicit Binary Extension Field `BinaryExtField t` and Power Basis -/

/-- Explicit finite field `𝔽_{2^{2·3^t}} = 𝔽₂[X] / (X^{2·3^t} + X^{3^t} + 1)`. -/
abbrev BinaryExtField (t : ℕ) : Type := AdjoinRoot (cyclotomicTrinomial t)

instance instFactIrreducibleCyclotomicTrinomial (t : ℕ) :
    Fact (Irreducible (cyclotomicTrinomial t)) :=
  ⟨irreducible_cyclotomicTrinomial t⟩

/-- `BinaryExtField t` has characteristic `2`. -/
theorem charP_binaryExtField (t : ℕ) : CharP (BinaryExtField t) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (BinaryExtField t)).injective 2

/-- Power basis `(1, α, ..., α^{2·3^t - 1})` of `BinaryExtField t` over `ZMod 2`. -/
noncomputable def binaryExtBasis (t : ℕ) :
    Module.Basis (Fin (2 * 3 ^ t)) (ZMod 2) (BinaryExtField t) :=
  ((AdjoinRoot.powerBasis (irreducible_cyclotomicTrinomial t).ne_zero).basis).reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_cyclotomicTrinomial]))

theorem binaryExtBasis_apply (t : ℕ) (i : Fin (2 * 3 ^ t)) :
    binaryExtBasis t i = (AdjoinRoot.root (cyclotomicTrinomial t)) ^ i.1 := by
  simp [binaryExtBasis, AdjoinRoot.powerBasis_gen]

/-! ### Moore Matrix Linear Independence and Matroid Truncation -/

/-- Over any field `K` of characteristic `2`, the `2^i`-th power map is `ZMod 2`-linear. -/
private theorem pow_two_pow_sum {K : Type*} [Field K] [Algebra (ZMod 2) K] [CharP K 2]
    {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) (v : ι → K) (i : ℕ) :
    (∑ j ∈ s, a j • v j) ^ (2 ^ i) = ∑ j ∈ s, a j • (v j) ^ (2 ^ i) := by
  have hfrob : ∀ x : K, (x ^ (2 ^ i)) = (iterateFrobenius K 2 i) x := fun x ↦ by
    simp [iterateFrobenius_def]
  have hring : ∀ (x y : K), (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i) := fun x y ↦ by
    rw [hfrob, hfrob, hfrob, map_add]
  have hsmul : ∀ (c : ZMod 2) (x : K), (c • x) ^ (2 ^ i) = c • x ^ (2 ^ i) := fun c x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]
    fin_cases c
    · change (algebraMap (ZMod 2) K 0 * x) ^ 2 ^ i = algebraMap (ZMod 2) K 0 * x ^ 2 ^ i
      rw [map_zero, zero_mul, zero_mul, zero_pow (by positivity)]
    · change (algebraMap (ZMod 2) K 1 * x) ^ 2 ^ i = algebraMap (ZMod 2) K 1 * x ^ 2 ^ i
      rw [map_one, one_mul, one_mul]
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (by positivity : 2 ^ i ≠ 0)]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, hring, hsmul, ih]

/-- **Moore matrix theorem** in characteristic `2`: if `v : Fin q → K` is `ZMod 2`-linearly
independent and `q ≤ s`, then the `s × q` Moore columns `j ↦ (i ↦ (v j) ^ (2 ^ i))` are
`K`-linearly independent. -/
theorem moore_linearIndependent {K : Type*} [Field K] [Algebra (ZMod 2) K] [CharP K 2]
    {q s : ℕ} (hqs : q ≤ s) {v : Fin q → K} (hv : LinearIndependent (ZMod 2) v) :
    LinearIndependent K (fun (j : Fin q) (i : Fin s) ↦ (v j) ^ (2 ^ i.1)) := by
  let A : Matrix (Fin q) (Fin q) K := fun i j ↦ (v j) ^ (2 ^ i.1)
  have hrows : LinearIndependent K (fun i : Fin q ↦ A i) := by
    rw [Fintype.linearIndependent_iff]
    intro lam hlam
    by_contra hne
    have hex : ∃ i : Fin q, lam i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne hall
    let P : Polynomial K := ∑ i : Fin q, C (lam i) * X ^ (2 ^ i.1)
    have hcoeff : ∀ i : Fin q, P.coeff (2 ^ i.1) = lam i := fun i ↦ by
      change (Polynomial.lcoeff K (2 ^ i.1)) P = lam i
      rw [map_sum]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
        split_ifs with h
        · exact absurd (Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) h).symm) hji
        · ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    obtain ⟨i₀, hi₀⟩ := hex
    have hP_ne : P ≠ 0 := fun h0 ↦ hi₀ (by rw [← hcoeff i₀, h0, coeff_zero])
    have hP_deg : P.natDegree < 2 ^ q := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      refine Finset.sup_lt_iff (by positivity : 0 < 2 ^ q) |>.mpr fun i _ ↦ ?_
      have hle : (C (lam i) * X ^ (2 ^ i.1)).natDegree ≤ 2 ^ i.1 := by
        calc (C (lam i) * X ^ (2 ^ i.1)).natDegree
            ≤ (C (lam i)).natDegree + (X ^ (2 ^ i.1)).natDegree := natDegree_mul_le
          _ = 2 ^ i.1 := by rw [natDegree_C, zero_add, natDegree_X_pow]
      exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by omega) i.2)
    have hPeval : ∀ a : Fin q → ZMod 2, P.eval (∑ j : Fin q, a j • v j) = 0 := fun a ↦ by
      change (Polynomial.evalRingHom (∑ j : Fin q, a j • v j)) P = 0
      rw [map_sum]
      have h1 : ∀ i : Fin q,
          (Polynomial.evalRingHom (∑ j : Fin q, a j • v j)) (C (lam i) * X ^ (2 ^ i.1)) =
          ∑ j : Fin q, (algebraMap (ZMod 2) K (a j)) * (lam i * (v j) ^ (2 ^ i.1)) := fun i ↦ by
        simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
        rw [pow_two_pow_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.mul_sum]
      have hj0 := congrFun hlam j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A] at hj0
      rw [hj0, mul_zero]
    let f : (Fin q → ZMod 2) → K := fun a ↦ ∑ j : Fin q, a j • v j
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have hsub : ∑ j : Fin q, (a j - b j) • v j = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hab
      have hzero := (Fintype.linearIndependent_iff.mp hv) (fun j ↦ a j - b j) hsub
      exact funext fun j ↦ sub_eq_zero.mp (hzero j)
    classical
    have hsub_roots : (Finset.univ : Finset (Fin q → ZMod 2)).image f ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact hPeval a
    have hcard_le : 2 ^ q ≤ P.natDegree := calc
      2 ^ q = Fintype.card (Fin q → ZMod 2) := by simp
      _ = ((Finset.univ : Finset (Fin q → ZMod 2)).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hAt_inj : Function.Injective (Matrix.mulVecLin A.transpose) := by
    rw [injective_iff_map_eq_zero]
    intro lam hlam
    ext i
    refine Fintype.linearIndependent_iff.mp hrows lam ?_ i
    ext j
    have hj := congrFun hlam j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply] at hj
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
  have hAt_surj : Function.Surjective (Matrix.mulVecLin A.transpose) :=
    LinearMap.injective_iff_surjective.mp hAt_inj
  let B : Matrix (Fin q) (Fin q) K :=
    Matrix.of fun i j ↦ (hAt_surj (Pi.single j 1)).choose i
  have hAtB : A.transpose * B = 1 := by
    ext i j
    have hcol := congrFun (hAt_surj (Pi.single j 1)).choose_spec i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.single_apply] at hcol
    simpa [Matrix.mul_apply, B, Matrix.one_apply, eq_comm] using hcol
  have hBtA : B.transpose * A = 1 := by
    have := congrArg Matrix.transpose hAtB
    simpa [Matrix.transpose_mul] using this
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hAc : Matrix.mulVec A c = 0 := by
    ext i
    have hi := congrFun hc ⟨i.1, lt_of_lt_of_le i.2 hqs⟩
    simpa [Matrix.mulVec, dotProduct, A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using hi
  have hc0 : c = 0 := by
    calc c = Matrix.mulVec (1 : Matrix (Fin q) (Fin q) K) c := (Matrix.one_mulVec c).symm
      _ = Matrix.mulVec (B.transpose * A) c := by rw [hBtA]
      _ = Matrix.mulVec B.transpose (Matrix.mulVec A c) :=
          (Matrix.mulVec_mulVec c B.transpose A).symm
      _ = 0 := by rw [hAc, Matrix.mulVec_zero]
  intro j; exact congrFun hc0 j

/-! ### Polynomial-Time Binary Truncation Construction -/

/-- Step function for computing the least `h = 3^t` with `d ≤ 2 * h`: multiplies by `3` while
`2 * h < d`. -/
@[expose] def truncHalfStep (d h : ℕ) : ℕ :=
  if 2 * h < d then 3 * h else h

/-- Deterministic unary half-degree `h = 3^t` satisfying `d ≤ 2 * h` and `h ≤ 3 * d + 1`. -/
@[expose] def truncHalf (d : ℕ) : ℕ :=
  (List.range d).foldl (fun h _ ↦ truncHalfStep d h) 1

/-- Specification of `truncHalf d`: it is a power of `3` satisfying `d ≤ 2 * 3^t` and linear size
`3^t ≤ 3 * d + 1`. -/
theorem truncHalf_spec (d : ℕ) :
    ∃ t : ℕ, truncHalf d = 3 ^ t ∧ d ≤ 2 * 3 ^ t ∧ truncHalf d ≤ 3 * d + 1 := by
  have hinv : ∀ k : ℕ,
      let h := (List.range k).foldl (fun h _ ↦ truncHalfStep d h) 1
      (∃ t : ℕ, h = 3 ^ t) ∧ h ≤ 3 * d + 1 ∧ (d ≤ 2 * h ∨ h = 3 ^ k) := by
    intro k
    induction k with
    | zero =>
      dsimp only [List.range_zero, List.foldl_nil]
      exact ⟨⟨0, rfl⟩, by omega, Or.inr rfl⟩
    | succ k ih =>
      obtain ⟨⟨t, ht⟩, hle, hor⟩ := ih
      have hfold : (List.range (k + 1)).foldl (fun h _ ↦ truncHalfStep d h) 1 =
          truncHalfStep d ((List.range k).foldl (fun h _ ↦ truncHalfStep d h) 1) := by
        rw [List.range_succ, List.foldl_append]; rfl
      dsimp only
      rw [hfold, truncHalfStep]
      split_ifs with hlt
      · refine ⟨⟨t + 1, by rw [ht]; ring⟩, by omega, Or.inr ?_⟩
        rcases hor with hge | heq
        · omega
        · rw [heq]; ring
      · exact ⟨⟨t, ht⟩, hle, Or.inl (by omega)⟩
  obtain ⟨⟨t, ht⟩, hle, hor⟩ := hinv d
  refine ⟨t, ht, ?_, hle⟩
  rcases hor with hge | heq
  · rwa [← ht]
  · have hpow : ∀ m : ℕ, m ≤ 2 * 3 ^ m := by
      intro m
      induction m with
      | zero => omega
      | succ n ih =>
        have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by omega)
        have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
        rw [h3]; omega
    rw [← ht, heq]; exact hpow d

/-- Lower `2 * h` bits of the cyclotomic trinomial `X^(2h) + X^h + 1`. -/
@[expose] def cyclotomicModLow (h : ℕ) : List Bool :=
  (List.range (2 * h)).map fun j ↦ (j == 0) || (j == h)

/-- Full coefficient list of length `2 * h + 1` of the monic cyclotomic trinomial
`X^(2h) + X^h + 1`. -/
@[expose] def cyclotomicModBits (h : ℕ) : List Bool :=
  cyclotomicModLow h ++ [true]

/-- `polyOfBits (cyclotomicModBits (3 ^ t))` equals `cyclotomicTrinomial t`. -/
theorem polyOfBits_cyclotomicModBits (t : ℕ) :
    Cslib.polyOfBits (cyclotomicModBits (3 ^ t)) = cyclotomicTrinomial t := by
  set h := 3 ^ t
  have hpos : 0 < h := by positivity
  have hlow_len : (cyclotomicModLow h).length = 2 * h := by
    simp [cyclotomicModLow]
  have hlow_poly : Cslib.polyOfBits (cyclotomicModLow h) = X ^ h + 1 := by
    have hsplit : cyclotomicModLow h =
        [true] ++ List.replicate (h - 1) false ++ [true] ++ List.replicate (h - 1) false := by
      apply List.ext_getElem
      · simp [cyclotomicModLow]; omega
      · intro i hi1 hi2
        simp only [cyclotomicModLow, List.getElem_map, List.getElem_range]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · by_cases hih : i < h
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp [hi0, show i ≠ h by omega]
          · by_cases hieq : i = h
            · subst hieq
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp [hi0, hieq]
    rw [hsplit, Cslib.polyOfBits_append, Cslib.polyOfBits_append, Cslib.polyOfBits_append,
      Cslib.polyOfBits_replicate_false]
    simp only [Cslib.polyOfBits_cons, Cslib.polyOfBits_nil, bitEquiv_symm_true, map_one,
      mul_zero, add_zero, mul_one, List.length_append, List.length_singleton, List.length_replicate,
      show 1 + (h - 1) = h by omega]
    ring
  rw [cyclotomicModBits, Cslib.polyOfBits_append, hlow_poly, hlow_len]
  simp only [Cslib.polyOfBits_cons, Cslib.polyOfBits_nil, bitEquiv_symm_true, map_one,
    mul_zero, add_zero, mul_one, cyclotomicTrinomial, h]
  ring

/-- Pad or truncate a binary column `col : List Bool` to length `w` (preserving its first `d` bits
and zero-padding positions `≥ d`). -/
@[expose] def padColToWidth (d w : ℕ) (col : List Bool) : List Bool :=
  (List.range w).map fun j ↦ if j < d then col.getD j false else false

/-- Compute the `s` Frobenius powers `[x, x^2, x^4, ..., x^(2^(s-1))]` in bit-coordinates using
multiplication table `tab`. -/
@[expose] def frobPowers (tab : List (List (List Bool))) (s : ℕ) (x : List Bool) :
    List (List Bool) :=
  ((List.range s).foldl
    (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
      (st.1 ++ [st.2], fieldMul tab st.2 st.2))
    ([], x)).1

/-- Deterministic polynomial-time linear truncation of a binary matrix (`m` columns of ambient
dimension `d`) to rank `s`, outputting the `m` Moore columns over `BinaryExtField t` where
`3^t = truncHalf d`. -/
@[expose] def truncateBinaryCols (d s : ℕ) (cols : List (List Bool)) :
    List (List (List Bool)) :=
  let h := truncHalf d
  let w := 2 * h
  let tab := powerMulTable (cyclotomicModBits h)
  cols.map fun col ↦ frobPowers tab s (padColToWidth d w col)

/-- Vector column interpretation of a binary column list `cols : List (List Bool)`
in `Fin d → ZMod 2`. -/
@[expose] def binaryColVec (d : ℕ) (cols : List (List Bool)) :
    Fin cols.length → (Fin d → ZMod 2) :=
  fun e i ↦ bitEquiv.symm ((cols[e.1]'e.2).getD i.1 false)

/-- Entrywise evaluation of `binaryColVec`. -/
theorem binaryColVec_apply (d : ℕ) (cols : List (List Bool))
    (e : Fin cols.length) (i : Fin d) :
    binaryColVec d cols e i = bitEquiv.symm ((cols[e.1]'e.2).getD i.1 false) :=
  rfl

/-- Vector column interpretation of a binary-extension matrix `extCols : List (List (List Bool))`
over `BinaryExtField t` in `Fin s → BinaryExtField t`. -/
@[expose] noncomputable def binExtColVec (t s : ℕ) (extCols : List (List (List Bool))) :
    Fin extCols.length → (Fin s → BinaryExtField t) :=
  fun e i ↦ fieldOfBits (binaryExtBasis t) ((extCols[e.1]'e.2).getD i.1 [])

/-- Entrywise evaluation of `binExtColVec`. -/
theorem binExtColVec_apply (t s : ℕ) (extCols : List (List (List Bool)))
    (e : Fin extCols.length) (i : Fin s) :
    binExtColVec t s extCols e i =
      fieldOfBits (binaryExtBasis t) ((extCols[e.1]'e.2).getD i.1 []) :=
  rfl

private theorem length_frobPowers_foldl (tab : List (List (List Bool))) (x : List Bool) (k : ℕ) :
    ((List.range k).foldl
      (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
        (st.1 ++ [st.2], fieldMul tab st.2 st.2)) ([], x)).1.length = k := by
  induction k with
  | zero => rfl
  | succ m ihm => rw [List.range_succ, List.foldl_append]; simp [ihm]

/-- Correctness of `frobPowers`: entry `i < s` represents `(fieldOfBits b x) ^ (2 ^ i)`. -/
private theorem frobPowers_spec {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    {b : Module.Basis (Fin w) (ZMod 2) F} {tab : List (List (List Bool))}
    (htab : IsMulTable b tab) (s : ℕ) (x : List Bool) :
    (frobPowers tab s x).length = s ∧
    ∀ i (hi : i < s),
      fieldOfBits b ((frobPowers tab s x)[i]'(by
        have hlen : (frobPowers tab s x).length = s := length_frobPowers_foldl tab x s
        omega)) = (fieldOfBits b x) ^ (2 ^ i) := by
  have hinv : ∀ k : ℕ,
      let st := (List.range k).foldl
        (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
          (st.1 ++ [st.2], fieldMul tab st.2 st.2)) ([], x)
      st.1.length = k ∧
      fieldOfBits b st.2 = (fieldOfBits b x) ^ (2 ^ k) ∧
      ∀ i (hi : i < k),
        fieldOfBits b (st.1[i]'(by rw [length_frobPowers_foldl]; exact hi)) =
          (fieldOfBits b x) ^ (2 ^ i) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, by simp, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨hlen, hcur, hprev⟩ := ih
      have hfold : (List.range (k + 1)).foldl
          (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
            (st.1 ++ [st.2], fieldMul tab st.2 st.2)) ([], x) =
          let st := (List.range k).foldl
            (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
              (st.1 ++ [st.2], fieldMul tab st.2 st.2)) ([], x)
          (st.1 ++ [st.2], fieldMul tab st.2 st.2) := by
        rw [List.range_succ, List.foldl_append]; rfl
      dsimp only
      refine ⟨by rw [hfold]; simp [hlen], ?_, ?_⟩
      · rw [hfold]
        dsimp only
        rw [fieldOfBits_fieldMul htab, hcur, ← pow_add, pow_succ]; ring_nf
      · intro i hi
        have h1eq : ((List.range (k + 1)).foldl
            (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
              (st.1 ++ [st.2], fieldMul tab st.2 st.2)) ([], x)).1 =
            ((List.range k).foldl
              (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
                (st.1 ++ [st.2], fieldMul tab st.2 st.2)) ([], x)).1 ++
            [((List.range k).foldl
              (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
                (st.1 ++ [st.2], fieldMul tab st.2 st.2)) ([], x)).2] := congrArg Prod.fst hfold
        simp only [h1eq]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
        · rw [List.getElem_append_left (by omega)]
          exact hprev i hilt
        · rw [List.getElem_append_right (by omega)]
          simp only [hlen, Nat.sub_self, List.getElem_singleton]
          exact hcur
  obtain ⟨hlen, _, hget⟩ := hinv s
  exact ⟨hlen, hget⟩

/-- Exact length of `truncateBinaryCols`. -/
theorem length_truncateBinaryCols (d s : ℕ) (cols : List (List Bool)) :
    (truncateBinaryCols d s cols).length = cols.length := by
  simp [truncateBinaryCols]

/-- **Main linear truncation theorem**: over `BinaryExtField t` (with `3^t = truncHalf d`), the
vector matroid of `truncateBinaryCols d s cols` equals `truncateMatroid` of the binary vector
matroid of `cols` to rank `s` (via the canonical index reindexing `Fin.cast`). -/
theorem vectorMatroid_truncateBinaryCols (d s : ℕ) (cols : List (List Bool)) :
    ∀ t : ℕ, truncHalf d = 3 ^ t → d ≤ 2 * 3 ^ t →
      Matroid.vectorMatroid (BinaryExtField t)
        (fun e : Fin cols.length ↦
          binExtColVec t s (truncateBinaryCols d s cols)
            (e.cast (length_truncateBinaryCols d s cols).symm))
        Set.univ =
      truncateMatroid (Matroid.vectorMatroid (ZMod 2) (binaryColVec d cols) Set.univ) s := by
  intro t ht hd_le
  have : CharP (BinaryExtField t) 2 := charP_binaryExtField t
  set w := 2 * 3 ^ t
  set b := binaryExtBasis t
  set tab := powerMulTable (cyclotomicModBits (3 ^ t))
  have hα : aeval (AdjoinRoot.root (cyclotomicTrinomial t))
      (Cslib.polyOfBits (cyclotomicModLow (3 ^ t) ++ [true])) = 0 := by
    change aeval (AdjoinRoot.root (cyclotomicTrinomial t))
      (Cslib.polyOfBits (cyclotomicModBits (3 ^ t))) = 0
    rw [polyOfBits_cyclotomicModBits, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htab : IsMulTable b tab :=
    isMulTable_powerMulTable (by simp [cyclotomicModLow]) _ hα b (binaryExtBasis_apply t)
  let emb : (Fin d → ZMod 2) →ₗ[ZMod 2] BinaryExtField t :=
    { toFun := fun u ↦ ∑ j : Fin d, u j • b ⟨j.1, lt_of_lt_of_le j.2 hd_le⟩
      map_add' := fun u₁ u₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    ext j
    have hrepr : (Finsupp.lapply (R := ZMod 2) (⟨j.1, lt_of_lt_of_le j.2 hd_le⟩ : Fin w))
        (b.repr (emb u)) = 0 := by rw [hu, map_zero, map_zero]
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul] at hrepr
    rw [Finset.sum_eq_single j] at hrepr
    · simpa using hrepr
    · intro k _ hkj
      have hne : (⟨k.1, lt_of_lt_of_le k.2 hd_le⟩ : Fin w) ≠ ⟨j.1, lt_of_lt_of_le j.2 hd_le⟩ :=
        fun h ↦ hkj (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hpad : ∀ e : Fin cols.length,
      fieldOfBits b (padColToWidth d w (cols[e.1]'e.2)) = emb (binaryColVec d cols e) := by
    intro e
    simp only [fieldOfBits, Cslib.BinaryField.ofBits, emb, LinearMap.coe_mk, AddHom.coe_mk,
      binaryColVec]
    have hsplit : ∑ j : Fin w,
          bitEquiv.symm ((padColToWidth d w (cols[e.1]'e.2)).getD j.1 false) • b j =
        ∑ j ∈ (Finset.univ : Finset (Fin w)).filter (fun j : Fin w ↦ j.1 < d),
          bitEquiv.symm ((padColToWidth d w (cols[e.1]'e.2)).getD j.1 false) • b j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      rw [List.getD_eq_getElem _ _ (by simp [padColToWidth, j.2])]
      simp [padColToWidth, show ¬ j.1 < d by omega, bitEquiv_symm_false]
    rw [hsplit]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hd_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun j hj ↦ ?_)
    have hjd : j.1 < d := (Finset.mem_filter.mp hj).2
    rw [List.getD_eq_getElem _ _ (by simp [padColToWidth, j.2])]
    simp [padColToWidth, hjd]
  have hentry : ∀ (e : Fin cols.length) (i : Fin s),
      binExtColVec t s (truncateBinaryCols d s cols)
        (e.cast (length_truncateBinaryCols d s cols).symm) i =
      (emb (binaryColVec d cols e)) ^ (2 ^ i.1) := by
    intro e i
    simp only [binExtColVec, Fin.val_cast]
    have hget : (truncateBinaryCols d s cols)[e.1]'(by rw [length_truncateBinaryCols]; exact e.2) =
        frobPowers tab s (padColToWidth d w (cols[e.1]'e.2)) := by
      simp [truncateBinaryCols, ht, tab, w]
    obtain ⟨hlen_fp, hfp⟩ := frobPowers_spec htab s (padColToWidth d w (cols[e.1]'e.2))
    rw [hget, List.getD_eq_getElem _ _ (by rw [hlen_fp]; exact i.2), hfp i.1 i.2, hpad e]
  refine Matroid.ext_indep (by simp [truncateMatroid_ground]) fun I _ ↦ ?_
  rw [truncateMatroid_indep_iff, Matroid.vectorMatroid_indep_iff, Matroid.vectorMatroid_indep_iff]
  simp only [Set.subset_univ, true_and]
  have hcol_eq : ∀ e : Fin cols.length,
      binExtColVec t s (truncateBinaryCols d s cols)
        (e.cast (length_truncateBinaryCols d s cols).symm) =
      (fun i : Fin s ↦ (emb (binaryColVec d cols e)) ^ (2 ^ i.1)) :=
    fun e ↦ funext (hentry e)
  simp only [hcol_eq]
  constructor
  · intro hli
    refine ⟨?_, ?_⟩
    · rw [linearIndependent_iff'] at hli ⊢
      intro tS g hsum x hx
      have h0 : ∑ e ∈ tS, (algebraMap (ZMod 2) (BinaryExtField t) (g e)) •
          (fun i : Fin s ↦ (emb (binaryColVec d cols e.1)) ^ (2 ^ i.1)) = 0 := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hsum_emb : ∑ e ∈ tS, g e • emb (binaryColVec d cols e.1) = 0 := by
          calc ∑ e ∈ tS, g e • emb (binaryColVec d cols e.1)
              = ∑ e ∈ tS, emb (g e • binaryColVec d cols e.1) :=
                Finset.sum_congr rfl fun e _ ↦ (map_smul emb (g e) _).symm
            _ = emb (∑ e ∈ tS, g e • binaryColVec d cols e.1) := (map_sum emb _ _).symm
            _ = 0 := by rw [hsum, map_zero]
        have hpow := congrArg (fun y : BinaryExtField t ↦ y ^ (2 ^ i.1)) hsum_emb
        rw [pow_two_pow_sum, zero_pow (by positivity : 2 ^ i.1 ≠ 0)] at hpow
        simpa [Algebra.smul_def] using hpow
      have hg0 := hli tS (fun e ↦ algebraMap (ZMod 2) (BinaryExtField t) (g e)) h0 x hx
      exact (algebraMap (ZMod 2) (BinaryExtField t)).injective (by simpa using hg0)
    · have : Fintype I := Fintype.ofFinite I
      have hcard_le : Fintype.card I ≤ s := by
        have hle := hli.fintype_card_le_finrank
        simpa [Module.finrank_fin_fun] using hle
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
      exact_mod_cast hcard_le
  · rintro ⟨hli, hcard⟩
    have : Fintype I := Fintype.ofFinite I
    have hq_le : Fintype.card I ≤ s := by
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hcard
      exact_mod_cast hcard
    let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    have hli_fin : LinearIndependent (ZMod 2)
        (fun j : Fin (Fintype.card I) ↦ emb (binaryColVec d cols (eI j).1)) := by
      have h1 : LinearIndependent (ZMod 2)
          (fun j : Fin (Fintype.card I) ↦ binaryColVec d cols (eI j).1) :=
        hli.comp eI eI.injective
      exact h1.map' emb (LinearMap.ker_eq_bot.mpr hemb_inj)
    have hmoore := moore_linearIndependent hq_le hli_fin
    have hcomp := hmoore.comp eI.symm eI.symm.injective
    simpa [Function.comp_def, Equiv.apply_symm_apply] using hcomp

/-! ### Deterministic Polynomial-Time Computability -/

attribute [local irreducible] ComputableInPolyTime

/-- `truncHalf` is computable in polynomial time (`encUnary → encUnary`). -/
theorem computableInPolyTime_truncHalf :
    ComputableInPolyTime truncHalf encUnary encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦ truncHalfStep p.1.1 p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    unfold truncHalfStep
    fun_prop
  have hgrowth_poly : PolyBounded (fun d : ℕ ↦ (encUnary d).length) (fun d : ℕ ↦ 3 * d + 1) :=
    ((PolyBounded.const 3).mul PolyBounded.self).add (PolyBounded.const 1) |>.mono fun d ↦ by
      simp [encUnary_apply]
  have hgrowth_step : ∀ (d state x : ℕ),
      x ∈ List.range d →
      (encUnary (truncHalfStep d state)).length ≤ (encUnary state).length + (3 * d + 1) := by
    intro d state _ _
    simp only [encUnary_apply, List.length_replicate, truncHalfStep]
    split_ifs <;> omega
  unfold truncHalf
  exact ComputableInPolyTime.foldlWith_of_bounded_growth ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_range' ComputableInPolyTime.id')
    (ComputableInPolyTime.const 1) hstep hgrowth_poly hgrowth_step

/-- `cyclotomicModBits` is computable in polynomial time (`encUnary → encBits`). -/
theorem computableInPolyTime_cyclotomicModBits :
    ComputableInPolyTime cyclotomicModBits encUnary encBits := by
  have hlow_list : ComputableInPolyTime cyclotomicModLow encUnary (encList encBool) := by
    unfold cyclotomicModLow
    have hr : ComputableInPolyTime (fun h : ℕ ↦ List.range (2 * h)) encUnary (encList encUnary) :=
      ComputableInPolyTime.unary_range' (by fun_prop)
    exact ComputableInPolyTime.mapWithInput hr (by fun_prop)
  unfold cyclotomicModBits
  exact ComputableInPolyTime.listToBits.comp
    (ComputableInPolyTime.listAppend' hlow_list (ComputableInPolyTime.const [true]))

private theorem computableInPolyTime_frobPowers :
    ComputableInPolyTime
      (fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ frobPowers p.1.1 p.1.2 p.2)
      (encPair (encPair encTable encUnary) encBits) (encList encBits) := by
  let encP := encPair (encPair encTable encUnary) encBits
  let encSt : (List (List Bool) × List Bool) ↪ List Bool :=
    encPair (encList encBits) encBits
  have hstep : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × (List (List Bool) × List Bool)) × ℕ ↦
        (q.1.2.1 ++ [q.1.2.2], fieldMul q.1.1 q.1.2.2 q.1.2.2))
      (encPair (encPair encTable encSt) encUnary) encSt := by
    have hfm : ComputableInPolyTime
        (fun q : (List (List (List Bool)) × (List (List Bool) × List Bool)) × ℕ ↦
          fieldMul q.1.1 q.1.2.2 q.1.2.2)
        (encPair (encPair encTable encSt) encUnary) encBits :=
      computableInPolyTime_fieldMul' (by fun_prop) (by fun_prop) (by fun_prop)
    have happ : ComputableInPolyTime
        (fun q : (List (List (List Bool)) × (List (List Bool) × List Bool)) × ℕ ↦
          q.1.2.1 ++ [q.1.2.2])
        (encPair (encPair encTable encSt) encUnary) (encList encBits) := by fun_prop
    exact happ.prod hfm
  have hpar : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ p.1.1) encP encTable :=
    (ComputableInPolyTime.fst encTable encUnary).comp
      (ComputableInPolyTime.fst (encPair encTable encUnary) encBits)
  have hs_pt : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ p.1.2) encP encUnary :=
    (ComputableInPolyTime.snd encTable encUnary).comp
      (ComputableInPolyTime.fst (encPair encTable encUnary) encBits)
  have hB_poly : PolyBounded
      (fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ (encP p).length)
      (fun p : (List (List (List Bool)) × ℕ) × List Bool ↦
        2 * (p.1.2 * (2 * (p.1.1.length + p.2.length) + 1)) + 1 +
          (p.1.1.length + p.2.length)) := by
    have h1 : ComputableInPolyTime
        (fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ p.1.1.length) encP encUnary := by
      fun_prop
    have h2 : ComputableInPolyTime
        (fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ p.2.length) encP encUnary := by
      fun_prop
    have hp1 := h1.polyBounded
    have hp2 := h2.polyBounded
    have hps := hs_pt.polyBounded
    have hsum := hp1.add hp2
    exact (((PolyBounded.const 2).mul
      (hps.mul (((PolyBounded.const 2).mul hsum).add (PolyBounded.const 1)))).add
      (PolyBounded.const 1)).add hsum
  have hstates : ∀ (p : (List (List (List Bool)) × ℕ) × List Bool)
      (i : ℕ), i ≤ (List.range p.1.2).length →
      (encSt (((List.range p.1.2).take i).foldl
        (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
          (st.1 ++ [st.2], fieldMul p.1.1 st.2 st.2))
        ([], p.2))).length ≤
        2 * (p.1.2 * (2 * (p.1.1.length + p.2.length) + 1)) + 1 +
          (p.1.1.length + p.2.length) := by
    intro p i hi
    rw [List.length_range] at hi
    have htake : (List.range p.1.2).take i = List.range i := by
      rw [List.take_range, Nat.min_eq_left hi]
    rw [htake]
    have hinv : ∀ k : ℕ,
        let st := (List.range k).foldl
          (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
            (st.1 ++ [st.2], fieldMul p.1.1 st.2 st.2))
          ([], p.2)
        st.2.length ≤ p.1.1.length + p.2.length ∧
        (encList encBits st.1).length ≤ k * (2 * (p.1.1.length + p.2.length) + 1) := by
      intro k
      induction k with
      | zero => simp [encList_nil]
      | succ k ih =>
        rw [List.range_succ, List.foldl_append]
        dsimp only [List.foldl_cons, List.foldl_nil]
        obtain ⟨h2, h1⟩ := ih
        refine ⟨by rw [length_fieldMul]; omega, ?_⟩
        simp only [encList_append, encList_cons, encList_nil, List.length_append, List.length_nil,
          add_zero, length_frame, encBits_apply]
        have hmul : (k + 1) * (2 * (p.1.1.length + p.2.length) + 1) =
            k * (2 * (p.1.1.length + p.2.length) + 1) + (2 * (p.1.1.length + p.2.length) + 1) := by
          ring
        omega
    obtain ⟨h2, h1⟩ := hinv i
    simp only [encSt, length_encPair, encBits_apply]
    have hle_mul : i * (2 * (p.1.1.length + p.2.length) + 1) ≤
        p.1.2 * (2 * (p.1.1.length + p.2.length) + 1) := Nat.mul_le_mul_right _ hi
    omega
  have hinit : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ (([] : List (List Bool)), p.2))
      encP encSt :=
    (ComputableInPolyTime.const (encIn := encP) (encOut := encList encBits)
      ([] : List (List Bool))).prod
      (ComputableInPolyTime.snd (encPair encTable encUnary) encBits)
  have hfold : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × ℕ) × List Bool ↦
        (List.range p.1.2).foldl
          (fun (st : List (List Bool) × List Bool) (_ : ℕ) ↦
            (st.1 ++ [st.2], fieldMul p.1.1 st.2 st.2))
          ([], p.2))
      encP encSt :=
    ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encSt)
      (encL := encList encUnary) (encP := encTable)
      (par := fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ p.1.1)
      (list := fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ List.range p.1.2)
      (init := fun p : (List (List (List Bool)) × ℕ) × List Bool ↦ ([], p.2))
      (step := fun tab (st : List (List Bool) × List Bool) (_ : ℕ) ↦
        (st.1 ++ [st.2], fieldMul tab st.2 st.2))
      hpar (ComputableInPolyTime.unary_range' hs_pt) hinit hstep hB_poly hstates
  unfold frobPowers
  exact (ComputableInPolyTime.fst (encList encBits) encBits).comp hfold

private theorem computableInPolyTime_padColToWidth :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool ↦ padColToWidth q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  let encQ := encPair (encPair encUnary encUnary) encBits
  unfold padColToWidth
  have hw : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool ↦ q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
  have hr : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool ↦ List.range q.1.2) encQ (encList encUnary) :=
    ComputableInPolyTime.unary_range' hw
  have hcol_list : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List Bool) × ℕ ↦ r.1.2)
      (encPair encQ encUnary) (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) encBits).comp
        (ComputableInPolyTime.fst encQ encUnary))
  have hget : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List Bool) × ℕ ↦ r.1.2.getD r.2 false)
      (encPair encQ encUnary) encBool := by
    have _ := hcol_list
    fun_prop
  have hbody : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List Bool) × ℕ ↦
        if r.2 < r.1.1.1 then r.1.2.getD r.2 false else false)
      (encPair encQ encUnary) encBool := by fun_prop
  exact ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWithInput hr hbody)

section TruncatePolyTime

attribute [local irreducible] truncHalf cyclotomicModBits frobPowers padColToWidth

/-- `truncateBinaryCols` is computable in polynomial time in `(d, s, cols)` with `d, s` in unary. -/
theorem computableInPolyTime_truncateBinaryCols :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) ↦ truncateBinaryCols p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encBits))
      (encList (encList encBits)) := by
  let encIn := encPair (encPair encUnary encUnary) (encList encBits)
  have hd : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) ↦ p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encBits))
  have hs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) ↦ p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encBits))
  have hhalf : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) ↦ truncHalf p.1.1) encIn encUnary :=
    computableInPolyTime_truncHalf.comp hd
  have hw : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) ↦ 2 * truncHalf p.1.1) encIn encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encIn := encIn) (encOut := encUnary) (2 : ℕ)).prod hhalf)
  have hmod : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) ↦ cyclotomicModBits (truncHalf p.1.1)) encIn encBits :=
    computableInPolyTime_cyclotomicModBits.comp hhalf
  have htab : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) ↦ powerMulTable (cyclotomicModBits (truncHalf p.1.1)))
      encIn encTable :=
    computableInPolyTime_powerMulTable.comp hmod
  have hpad : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List Bool)) × List Bool ↦
        padColToWidth q.1.1.1 (2 * truncHalf q.1.1.1) q.2)
      (encPair encIn encBits) encBits :=
    computableInPolyTime_padColToWidth.comp
      ((((hd.comp (ComputableInPolyTime.fst encIn encBits)).prod
        (hw.comp (ComputableInPolyTime.fst encIn encBits)))).prod
        (ComputableInPolyTime.snd encIn encBits))
  have hcol_map : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List Bool)) × List Bool ↦
        frobPowers (powerMulTable (cyclotomicModBits (truncHalf q.1.1.1))) q.1.1.2
          (padColToWidth q.1.1.1 (2 * truncHalf q.1.1.1) q.2))
      (encPair encIn encBits) (encList encBits) :=
    computableInPolyTime_frobPowers.comp
      (((htab.comp (ComputableInPolyTime.fst encIn encBits)).prod
        (hs.comp (ComputableInPolyTime.fst encIn encBits))).prod hpad)
  unfold truncateBinaryCols
  dsimp only
  exact ComputableInPolyTime.mapWithInput
    (f := fun p col ↦
      frobPowers (powerMulTable (cyclotomicModBits (truncHalf p.1.1))) p.1.2
        (padColToWidth p.1.1 (2 * truncHalf p.1.1) col))
    (list := fun p : (ℕ × ℕ) × List (List Bool) ↦ p.2)
    (ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encBits)) hcol_map

end TruncatePolyTime

end LinearTruncation

end Papers.arxiv_2506_22010
