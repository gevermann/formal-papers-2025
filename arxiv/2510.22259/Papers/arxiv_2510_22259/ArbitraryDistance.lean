module

public import Papers.arxiv_2510_22259.BchEquiv
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Conghui Xie, Cunsheng Ding,
   "Infinitely many families of distance-optimal binary linear codes with respect to the sphere
   packing bound", arXiv:2510.22259 (v1), https://arxiv.org/abs/2510.22259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22259/README.md.
-/

/-!
# Section 7 and Section 9: Distance-Optimal Binary BCH Codes with Arbitrarily Large Distance

This module formalizes Section 7 (including Table 1 and the infinite-family corollary) and the
Section 9 sphere-packing negative remarks of `arXiv:2510.22259v1` under standard Lean axioms:

- **Section 7 arithmetic and Lemma 7.1 (`lem_secfinal`)**: for `n = (2 ^ s - 1) / lam` with
  `lam ∣ 2 ^ s - 1` and `lam < 2 ^ (s / 2)`, proves `2 ^ (s / 2) < n`, `n ∣ 2 ^ s - 1`,
  `Nat.Coprime 2 n`, `orderOf (2 : ZMod n) = s`, primitive root construction
  (`isPrimitiveRoot_secfinal_of_primitive`, `exists_isPrimitiveRoot_secfinal_galoisField`), and
  coset sizes and coset leaders (`lem_secfinal`).
- **Threshold definitions and Theorem 7.2 (`thm_infinite`)**: defines `sTwo`, `errPoly`,
  `aCoeffBound`, `sOne`, and `sThresh`, proves `thm_infinite` (parameters
  `[n, n - 1 - (ℓ - 1) * s, 2 * ℓ]` and sphere-packing optimality for `s ≥ sThresh ℓ lam`), and
  derives the infinite-family corollary `exists_infinite_family_distanceOptimal_of_odd_lam`.
- **Table 1 (`lam = 1`, `ℓ = 2..10`)**: proves the monotonicity criterion
  `distanceOptimal_mersenne_of_base`, establishes all 9 rows of Table 1 for all `s ≥ s_tab` together
  with exact threshold sharpness at `s_tab - 1`, and verifies the `s = 4, ℓ = 3` (`n = 15`) cosets.
- **Section 9 sphere-packing negative remarks**: proves upper bounds on `hammingBallVolume 2 n ℓ`
  for `n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)` (`ℓ ≥ 4`) and `n = 2 ^ (2 * s) + 2 ^ s + 1` (`ℓ ≥ 3`),
  showing why the sphere-packing criterion fails to force `d ≤ 2 * ℓ` for those codes.
-/

public section

namespace Papers.arxiv_2510_22259

open Finset Polynomial TauCeti

/-! ### 1. Section 7 arithmetic and Lemma 7.1 (`lem_secfinal`) -/

section Section7Arithmetic

private lemma nat_lt_two_pow : ∀ k : ℕ, k < 2 ^ k
  | 0 => by decide
  | k + 1 => by have := nat_lt_two_pow k; rw [pow_succ']; omega

private lemma two_pow_ge_two {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k :=
  (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hk)

/-- `0 < 2 ^ s - 1` for every `1 ≤ s`. -/
theorem mersenne_n_pos {s : ℕ} (hs : 1 ≤ s) : 0 < 2 ^ s - 1 := by
  have : 2 ≤ 2 ^ s := two_pow_ge_two hs
  omega

/-- `0 < 2 ^ s - 1` when `2 ≤ ℓ`, `2 * ℓ ≤ 2 ^ s₀`, and `s₀ ≤ s`. -/
theorem mersenne_n_pos_of_base {ℓ s₀ s : ℕ} (hℓ : 2 ≤ ℓ) (hle : 2 * ℓ ≤ 2 ^ s₀)
    (hs : s₀ ≤ s) : 0 < 2 ^ s - 1 := by
  have : 2 ^ s₀ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  omega

/-- `0 < (2 ^ s - 1) / lam` whenever `1 ≤ s` and `lam ∣ 2 ^ s - 1`. -/
theorem secfinal_n_pos {s lam : ℕ} (hs : 1 ≤ s) (hdvd : lam ∣ 2 ^ s - 1) :
    0 < (2 ^ s - 1) / lam := by
  have hmul := Nat.div_mul_cancel hdvd
  have h2 : 2 ≤ 2 ^ s := two_pow_ge_two hs
  by_contra h0
  have hz : (2 ^ s - 1) / lam = 0 := Nat.eq_zero_of_not_pos h0
  rw [hz, zero_mul] at hmul
  omega

/-- Lower bound `2 ^ (s / 2) < (2 ^ s - 1) / lam` for `2 ≤ s`, `1 ≤ lam`, `lam ∣ 2 ^ s - 1`, and
`lam < 2 ^ (s / 2)`. -/
theorem two_pow_half_lt_secfinal {s lam : ℕ} (hs : 2 ≤ s) (hlam1 : 1 ≤ lam)
    (hdvd : lam ∣ 2 ^ s - 1) (hlam_lt : lam < 2 ^ (s / 2)) :
    2 ^ (s / 2) < (2 ^ s - 1) / lam := by
  set n := (2 ^ s - 1) / lam
  have hn_mul : n * lam = 2 ^ s - 1 := Nat.div_mul_cancel hdvd
  have hhalf2 : 2 ≤ 2 ^ (s / 2) := two_pow_ge_two (by omega)
  have h2s_le : 2 ^ (2 * (s / 2)) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul_lt : 2 ^ (s / 2) * lam < n * lam := by
    zify [Nat.one_le_pow s 2 (by decide)] at hn_mul
    zify [Nat.one_le_pow (s / 2) 2 (by decide), Nat.one_le_pow s 2 (by decide)]
    have hlam_z : (lam : ℤ) ≤ (2 : ℤ) ^ (s / 2) - 1 := by
      have : lam ≤ 2 ^ (s / 2) - 1 := by omega
      zify [Nat.one_le_pow (s / 2) 2 (by decide)] at this
      exact this
    have hhalf_z : (2 : ℤ) ≤ (2 : ℤ) ^ (s / 2) := by exact_mod_cast hhalf2
    have h2s_z : (2 : ℤ) ^ (2 * (s / 2)) ≤ (2 : ℤ) ^ s := by exact_mod_cast h2s_le
    rw [mul_comm 2 (s / 2), pow_mul] at h2s_z
    have hstep : (2 : ℤ) ^ (s / 2) * (lam : ℤ) ≤ (2 : ℤ) ^ (s / 2) * ((2 : ℤ) ^ (s / 2) - 1) :=
      mul_le_mul_of_nonneg_left hlam_z (by positivity)
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

private lemma secfinal_n_dvd {s lam : ℕ} (hdvd : lam ∣ 2 ^ s - 1) :
    (2 ^ s - 1) / lam ∣ 2 ^ s - 1 :=
  Nat.div_dvd_of_dvd hdvd

/-- Oddness (`Nat.Coprime 2 n`) for `n = (2 ^ s - 1) / lam` when `1 ≤ s` and `lam ∣ 2 ^ s - 1`. -/
theorem secfinal_n_odd {s lam : ℕ} (hs : 1 ≤ s) (hdvd : lam ∣ 2 ^ s - 1) :
    Nat.Coprime 2 ((2 ^ s - 1) / lam) := by
  obtain ⟨m, hm⟩ := dvd_pow_self 2 (show s ≠ 0 by omega)
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    have : 0 < 2 ^ s := by positivity
    omega
  exact (Nat.coprime_two_left.mpr ⟨m - 1, by omega⟩).coprime_dvd_right (secfinal_n_dvd hdvd)

/-- Multiplicative order of `2` modulo `n = (2 ^ s - 1) / lam` equals `s` when `2 ≤ s`,
`1 ≤ lam`, `lam ∣ 2 ^ s - 1`, and `lam < 2 ^ (s / 2)`. -/
theorem orderOf_two_secfinal {s lam : ℕ} (hs : 2 ≤ s) (hlam1 : 1 ≤ lam)
    (hdvd : lam ∣ 2 ^ s - 1) (hlam_lt : lam < 2 ^ (s / 2)) :
    orderOf (2 : ZMod ((2 ^ s - 1) / lam)) = s := by
  set n := (2 ^ s - 1) / lam
  have hn_lo : 2 ^ (s / 2) < n := two_pow_half_lt_secfinal hs hlam1 hdvd hlam_lt
  have hn_pos : 0 < n := lt_of_le_of_lt (by positivity) hn_lo
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (2 : ZMod n) ^ s = 1 := by
    rw [← sub_eq_zero,
      show (2 : ZMod n) ^ s - 1 = ((2 ^ s - 1 : ℕ) : ZMod n) by
        rw [Nat.cast_sub (Nat.one_le_pow s 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one],
      ZMod.natCast_eq_zero_iff]
    exact secfinal_n_dvd hdvd
  have hdvd_ord : orderOf (2 : ZMod n) ∣ s := orderOf_dvd_of_pow_eq_one hpow
  by_contra hne
  have hle : orderOf (2 : ZMod n) ≤ s / 2 := by
    obtain ⟨k, hk⟩ := hdvd_ord
    have hk2 : 2 ≤ k := by
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2 <;> omega
    have hmul := Nat.mul_le_mul_left (orderOf (2 : ZMod n)) hk2
    omega
  have hord_pos : 0 < orderOf (2 : ZMod n) := by
    rw [show (2 : ZMod n) =
      ((ZMod.unitOfCoprime 2 (secfinal_n_odd (by omega) hdvd) : (ZMod n)ˣ) : ZMod n) from rfl,
      orderOf_units]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  have hndvd : n ∣ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff,
      show ((2 ^ orderOf (2 : ZMod n) - 1 : ℕ) : ZMod n) =
          (2 : ZMod n) ^ orderOf (2 : ZMod n) - 1 by
        rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one],
      pow_orderOf_eq_one, sub_self]
  have hle_n : n ≤ 2 ^ orderOf (2 : ZMod n) - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hord_pos.ne' (by decide))) hndvd
  have hpow_le : 2 ^ orderOf (2 : ZMod n) ≤ 2 ^ (s / 2) :=
    Nat.pow_le_pow_right (by decide) hle
  omega

/-- If `α` is a primitive `(2 ^ s - 1)`-th root of unity for `1 ≤ s` and `lam ∣ 2 ^ s - 1`, then
`α ^ lam` is a primitive `((2 ^ s - 1) / lam)`-th root of unity. -/
theorem isPrimitiveRoot_secfinal_of_primitive {K : Type*} [CommMonoid K] {s lam : ℕ}
    (hs : 1 ≤ s) (hdvd : lam ∣ 2 ^ s - 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ s - 1)) :
    IsPrimitiveRoot (α ^ lam) ((2 ^ s - 1) / lam) :=
  hα.pow (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide)))
    (Nat.mul_div_cancel' hdvd).symm

/-- Existence of a primitive `((2 ^ s - 1) / lam)`-th root of unity in `GaloisField 2 s` when
`1 ≤ s` and `lam ∣ 2 ^ s - 1`. -/
theorem exists_isPrimitiveRoot_secfinal_galoisField {s lam : ℕ} (hs : 1 ≤ s)
    (hdvd : lam ∣ 2 ^ s - 1) :
    ∃ β : GaloisField 2 s, IsPrimitiveRoot β ((2 ^ s - 1) / lam) := by
  classical
  have : Fintype (GaloisField 2 s) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 s)ˣ)
  have hcard : Fintype.card (GaloisField 2 s) = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 s (by omega)
  have hord : orderOf (u : GaloisField 2 s) = 2 ^ s - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  exact ⟨(u : GaloisField 2 s) ^ lam,
    isPrimitiveRoot_secfinal_of_primitive hs hdvd (IsPrimitiveRoot.iff_orderOf.mpr hord)⟩

/-- **Lemma 7.1**: for `3 ≤ s`, `1 ≤ lam`, `lam ∣ 2 ^ s - 1`, and `lam < 2 ^ (s / 2)` with
`n = (2 ^ s - 1) / lam`, `orderOf (2 : ZMod n) = s` and every odd `i` with
`1 ≤ i ≤ 2 ^ ((s + 1) / 2) / lam` is a coset leader of its `2`-cyclotomic coset of size `s`. -/
theorem lem_secfinal {s lam : ℕ} (hs : 3 ≤ s) (hlam1 : 1 ≤ lam) (hdvd : lam ∣ 2 ^ s - 1)
    (hlam_lt : lam < 2 ^ (s / 2)) :
    let n := (2 ^ s - 1) / lam
    orderOf (2 : ZMod n) = s ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ ((s + 1) / 2) / lam → Odd i →
        (i < n ∧ ZMod.IsCosetLeader n 2 (i : ZMod n)) ∧
          #(ZMod.cyclotomicCoset n 2 (i : ZMod n)) = s := by
  dsimp only
  set n := (2 ^ s - 1) / lam
  have hn_lo_s : 2 ^ (s / 2) < n := two_pow_half_lt_secfinal (by omega) hlam1 hdvd hlam_lt
  have hn_pos : 0 < n := lt_of_le_of_lt (by positivity) hn_lo_s
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hord : orderOf (2 : ZMod n) = s := orderOf_two_secfinal (by omega) hlam1 hdvd hlam_lt
  have hcop : Nat.Coprime 2 n := secfinal_n_odd (by omega) hdvd
  have hm2 : 2 ≤ orderOf (2 : ZMod n) := by rw [hord]; omega
  have hn_lo : 2 ^ (orderOf (2 : ZMod n) / 2) < n := by rwa [hord]
  have hn_hi : n ≤ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [hord]
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide)))
      (secfinal_n_dvd hdvd)
  refine ⟨hord, fun i hi1 hi_le hi_odd ↦ ?_⟩
  have hnot2 : ¬ 2 ∣ i := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hi_odd
  have hi_bound :
      i ≤ n * 2 ^ ((orderOf (2 : ZMod n) + 1) / 2) / (2 ^ orderOf (2 : ZMod n) - 1) := by
    rw [hord, (Nat.div_mul_cancel hdvd).symm, Nat.mul_div_mul_left _ lam hn_pos]
    exact hi_le
  obtain ⟨hcard, hlead⟩ :=
    lem_aks_of_two_le_orderOf hcop (by decide) hm2 hn_lo hn_hi hi1 hi_bound
  exact ⟨hlead hnot2, hord ▸ hcard⟩

end Section7Arithmetic

/-! ### 2. Threshold definitions, Theorem 7.2 (`thm_infinite`), and infinite-family corollary -/

section Section7Thresholds

/-- Existence of `s ≥ 1` with `(2 * ℓ - 1) * lam ≤ 2 ^ ((s + 1) / 2)`. -/
theorem exists_sTwo (ℓ lam : ℕ) :
    ∃ s : ℕ, 1 ≤ s ∧ (2 * ℓ - 1) * lam ≤ 2 ^ ((s + 1) / 2) := by
  refine ⟨2 * ((2 * ℓ - 1) * lam) + 1, by omega, ?_⟩
  rw [show (2 * ((2 * ℓ - 1) * lam) + 1 + 1) / 2 = (2 * ℓ - 1) * lam + 1 by omega]
  have hlt := nat_lt_two_pow ((2 * ℓ - 1) * lam)
  have hle : 2 ^ ((2 * ℓ - 1) * lam) ≤ 2 ^ ((2 * ℓ - 1) * lam + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Least positive integer `s ≥ 1` such that `(2 * ℓ - 1) * lam ≤ 2 ^ ((s + 1) / 2)`. -/
def sTwo (ℓ lam : ℕ) : ℕ := Nat.find (exists_sTwo ℓ lam)

/-- Definitional expansion of `sTwo`. -/
theorem sTwo_def (ℓ lam : ℕ) : sTwo ℓ lam = Nat.find (exists_sTwo ℓ lam) := by rfl

/-- `1 ≤ sTwo ℓ lam` for all `ℓ` and `lam`. -/
theorem one_le_sTwo (ℓ lam : ℕ) : 1 ≤ sTwo ℓ lam := by
  exact (Nat.find_spec (exists_sTwo ℓ lam)).1

/-- Specification bound `(2 * ℓ - 1) * lam ≤ 2 ^ ((sTwo ℓ lam + 1) / 2)`. -/
theorem le_two_pow_sTwo (ℓ lam : ℕ) :
    (2 * ℓ - 1) * lam ≤ 2 ^ ((sTwo ℓ lam + 1) / 2) := by
  exact (Nat.find_spec (exists_sTwo ℓ lam)).2

/-- Minimality of `sTwo ℓ lam`. -/
theorem sTwo_le {ℓ lam s : ℕ} (hs : 1 ≤ s) (h : (2 * ℓ - 1) * lam ≤ 2 ^ ((s + 1) / 2)) :
    sTwo ℓ lam ≤ s := by
  exact Nat.find_min' (exists_sTwo ℓ lam) ⟨hs, h⟩

/-- The integer polynomial `∑_{i=0}^ℓ (ℓ! / i!) * X^(i↓) - 2 * ℓ! * (lam * X + 1)^(ℓ - 1)` whose
evaluation at `n` equals `ℓ! * (∑_{i=0}^ℓ binom(n, i) - 2 * (lam * n + 1)^(ℓ - 1))`. -/
noncomputable def errPoly (ℓ lam : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (ℓ + 1),
    ((ℓ.factorial / i.factorial : ℕ) : ℤ) • descPochhammer ℤ i -
    (2 * (ℓ.factorial : ℤ)) • ((lam : ℤ[X]) * Polynomial.X + 1) ^ (ℓ - 1)

/-- Definitional expansion of `errPoly`. -/
theorem errPoly_def (ℓ lam : ℕ) :
    errPoly ℓ lam =
      ∑ i ∈ Finset.range (ℓ + 1),
        ((ℓ.factorial / i.factorial : ℕ) : ℤ) • descPochhammer ℤ i -
        (2 * (ℓ.factorial : ℤ)) • ((lam : ℤ[X]) * Polynomial.X + 1) ^ (ℓ - 1) := by rfl

/-- Evaluation of `errPoly ℓ lam` at a natural number `n : ℤ`. -/
theorem errPoly_eval_natCast (ℓ lam n : ℕ) :
    (errPoly ℓ lam).eval (n : ℤ) =
      (ℓ.factorial : ℤ) *
        (∑ i ∈ Finset.range (ℓ + 1), (n.choose i : ℤ) -
          2 * ((lam : ℤ) * (n : ℤ) + 1) ^ (ℓ - 1)) := by
  rw [errPoly_def, Polynomial.eval_sub, ← Polynomial.coe_evalRingHom, map_sum,
    Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X,
    Polynomial.eval_one]
  have hsum : ∑ i ∈ Finset.range (ℓ + 1),
        (((ℓ.factorial / i.factorial : ℕ) : ℤ) • descPochhammer ℤ i).eval (n : ℤ) =
      (ℓ.factorial : ℤ) * ∑ i ∈ Finset.range (ℓ + 1), (n.choose i : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdvd : i.factorial ∣ ℓ.factorial :=
      Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [Polynomial.eval_smul, smul_eq_mul, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    norm_cast
    rw [← mul_assoc, Nat.div_mul_cancel hdvd]
  rw [hsum]; ring

private lemma degree_errPoly_tail_lt {ℓ lam : ℕ} (hℓ : 2 ≤ ℓ) :
    (∑ i ∈ Finset.range ℓ,
      ((ℓ.factorial / i.factorial : ℕ) : ℤ) • descPochhammer ℤ i -
      (2 * (ℓ.factorial : ℤ)) • ((lam : ℤ[X]) * Polynomial.X + 1) ^ (ℓ - 1)).degree <
      (descPochhammer ℤ ℓ).degree := by
  have hnat_sum : (∑ i ∈ Finset.range ℓ,
      ((ℓ.factorial / i.factorial : ℕ) : ℤ) • descPochhammer ℤ i).natDegree ≤ ℓ - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have hi_lt : i < ℓ := Finset.mem_range.mp hi
    exact (Polynomial.natDegree_smul_le _ _).trans
      ((descPochhammer_natDegree ℤ i).le.trans (by omega))
  have hlin : ((lam : ℤ[X]) * Polynomial.X + 1).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [Polynomial.natDegree_one]
    have hmul : ((lam : ℤ[X]) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_natCast, Polynomial.natDegree_X]
    omega
  have hnat_sub : ((2 * (ℓ.factorial : ℤ)) •
      ((lam : ℤ[X]) * Polynomial.X + 1) ^ (ℓ - 1)).natDegree ≤ ℓ - 1 := by
    refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_pow_le).trans ?_)
    calc
      (ℓ - 1) * ((lam : ℤ[X]) * Polynomial.X + 1).natDegree ≤ (ℓ - 1) * 1 :=
        Nat.mul_le_mul_left _ hlin
      _ = ℓ - 1 := mul_one _
  have hnat_tail : (∑ i ∈ Finset.range ℓ,
      ((ℓ.factorial / i.factorial : ℕ) : ℤ) • descPochhammer ℤ i -
      (2 * (ℓ.factorial : ℤ)) • ((lam : ℤ[X]) * Polynomial.X + 1) ^ (ℓ - 1)).natDegree ≤ ℓ - 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hnat_sum hnat_sub)
  exact Polynomial.degree_lt_degree (by rw [descPochhammer_natDegree]; omega)

private lemma errPoly_split {ℓ lam : ℕ} :
    errPoly ℓ lam = descPochhammer ℤ ℓ +
      (∑ i ∈ Finset.range ℓ,
        ((ℓ.factorial / i.factorial : ℕ) : ℤ) • descPochhammer ℤ i -
        (2 * (ℓ.factorial : ℤ)) • ((lam : ℤ[X]) * Polynomial.X + 1) ^ (ℓ - 1)) := by
  rw [errPoly_def, Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos ℓ)]
  simp only [Nat.cast_one, one_smul]
  abel

/-- `errPoly ℓ lam` is monic for `2 ≤ ℓ`. -/
theorem errPoly_monic {ℓ lam : ℕ} (hℓ : 2 ≤ ℓ) : (errPoly ℓ lam).Monic := by
  rw [errPoly_split]
  exact (monic_descPochhammer (R := ℤ) ℓ).add_of_left (degree_errPoly_tail_lt hℓ)

/-- `errPoly ℓ lam` has `natDegree = ℓ` for `2 ≤ ℓ`. -/
theorem errPoly_natDegree {ℓ lam : ℕ} (hℓ : 2 ≤ ℓ) : (errPoly ℓ lam).natDegree = ℓ := by
  rw [errPoly_split, Polynomial.natDegree_add_eq_left_of_degree_lt (degree_errPoly_tail_lt hℓ),
    descPochhammer_natDegree]

/-- Maximum absolute value `a(ℓ, lam)` among the lower-degree coefficients `0 ≤ i < ℓ` of
`errPoly ℓ lam`. -/
noncomputable def aCoeffBound (ℓ lam : ℕ) : ℕ :=
  (Finset.range ℓ).sup fun i ↦ ((errPoly ℓ lam).coeff i).natAbs

/-- Definitional expansion of `aCoeffBound`. -/
theorem aCoeffBound_def (ℓ lam : ℕ) :
    aCoeffBound ℓ lam = (Finset.range ℓ).sup fun i ↦ ((errPoly ℓ lam).coeff i).natAbs := by rfl

/-- Coefficient bound `|a_i(ℓ, lam)| ≤ aCoeffBound ℓ lam` for `i < ℓ`. -/
theorem natAbs_coeff_errPoly_le {ℓ lam i : ℕ} (hi : i < ℓ) :
    ((errPoly ℓ lam).coeff i).natAbs ≤ aCoeffBound ℓ lam := by
  exact Finset.le_sup (f := fun j ↦ ((errPoly ℓ lam).coeff j).natAbs) (Finset.mem_range.mpr hi)

/-- Existence of `s ≥ 1` with `1 + ℓ * lam * aCoeffBound ℓ lam < 2 ^ ((s + 1) / 2)`. -/
theorem exists_sOne (ℓ lam : ℕ) :
    ∃ s : ℕ, 1 ≤ s ∧ 1 + ℓ * lam * aCoeffBound ℓ lam < 2 ^ ((s + 1) / 2) := by
  refine ⟨2 * (1 + ℓ * lam * aCoeffBound ℓ lam) + 1, by omega, ?_⟩
  rw [show (2 * (1 + ℓ * lam * aCoeffBound ℓ lam) + 1 + 1) / 2 =
    (1 + ℓ * lam * aCoeffBound ℓ lam) + 1 by omega]
  have hlt := nat_lt_two_pow (1 + ℓ * lam * aCoeffBound ℓ lam)
  have hle : 2 ^ (1 + ℓ * lam * aCoeffBound ℓ lam) ≤
      2 ^ (1 + ℓ * lam * aCoeffBound ℓ lam + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Least positive integer `s ≥ 1` such that
`1 + ℓ * lam * aCoeffBound ℓ lam < 2 ^ ((s + 1) / 2)`. -/
noncomputable def sOne (ℓ lam : ℕ) : ℕ := Nat.find (exists_sOne ℓ lam)

/-- Definitional expansion of `sOne`. -/
theorem sOne_def (ℓ lam : ℕ) : sOne ℓ lam = Nat.find (exists_sOne ℓ lam) := by rfl

/-- `1 ≤ sOne ℓ lam` for all `ℓ` and `lam`. -/
theorem one_le_sOne (ℓ lam : ℕ) : 1 ≤ sOne ℓ lam := by
  exact (Nat.find_spec (exists_sOne ℓ lam)).1

/-- Specification bound `1 + ℓ * lam * aCoeffBound ℓ lam < 2 ^ ((sOne ℓ lam + 1) / 2)`. -/
theorem lt_two_pow_sOne (ℓ lam : ℕ) :
    1 + ℓ * lam * aCoeffBound ℓ lam < 2 ^ ((sOne ℓ lam + 1) / 2) := by
  exact (Nat.find_spec (exists_sOne ℓ lam)).2

/-- Minimality of `sOne ℓ lam`. -/
theorem sOne_le {ℓ lam s : ℕ} (hs : 1 ≤ s)
    (h : 1 + ℓ * lam * aCoeffBound ℓ lam < 2 ^ ((s + 1) / 2)) :
    sOne ℓ lam ≤ s := by
  exact Nat.find_min' (exists_sOne ℓ lam) ⟨hs, h⟩

/-- Combined threshold `sThresh ℓ lam = max (sOne ℓ lam) (sTwo ℓ lam)` for Theorem 7.2. -/
noncomputable def sThresh (ℓ lam : ℕ) : ℕ := max (sOne ℓ lam) (sTwo ℓ lam)

/-- Definitional expansion of `sThresh`. -/
theorem sThresh_def (ℓ lam : ℕ) : sThresh ℓ lam = max (sOne ℓ lam) (sTwo ℓ lam) := by rfl

/-- `0 < (2 ^ s - 1) / lam` whenever `sThresh ℓ lam ≤ s` and `lam ∣ 2 ^ s - 1`. -/
theorem secfinal_n_pos_of_sThresh {ℓ lam s : ℕ} (hs : sThresh ℓ lam ≤ s)
    (hdvd : lam ∣ 2 ^ s - 1) : 0 < (2 ^ s - 1) / lam :=
  secfinal_n_pos ((one_le_sTwo ℓ lam).trans ((le_max_right _ _).trans (sThresh_def ℓ lam ▸ hs)))
    hdvd

private lemma exists_odd_mul_two_pow :
    ∀ j : ℕ, 1 ≤ j → ∃ e m : ℕ, Odd m ∧ m ≤ j ∧ j = m * 2 ^ e
  | 0, h => by omega
  | j + 1, _ => by
    by_cases hodd : Odd (j + 1)
    · exact ⟨0, j + 1, hodd, le_rfl, by simp⟩
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
      have hk1 : 1 ≤ k := by omega
      have hlt : k < j + 1 := by omega
      obtain ⟨e, m, hm_odd, hm_le, hm_eq⟩ := exists_odd_mul_two_pow k hk1
      exact ⟨e + 1, m, hm_odd, hm_le.trans hlt.le,
        by rw [show j + 1 = k * 2 by omega, hm_eq, mul_assoc, pow_succ]⟩
termination_by j => j

private lemma hammingBallVolume_two_le_two_pow (n ℓ : ℕ) :
    hammingBallVolume 2 n ℓ ≤ 2 ^ n := by
  rw [hammingBallVolume_def]
  have hsum : ∑ j ∈ Finset.range (ℓ + 1), n.choose j * (2 - 1) ^ j =
      ∑ j ∈ Finset.range (ℓ + 1), n.choose j := Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum]
  rcases le_or_gt ℓ n with hle | hgt
  · exact (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans_eq
      (Nat.sum_range_choose n)
  · have hsub : Finset.range (n + 1) ⊆ Finset.range (ℓ + 1) := Finset.range_mono (by omega)
    have hzero : ∑ j ∈ Finset.range (ℓ + 1) \ Finset.range (n + 1), n.choose j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        exact Nat.choose_eq_zero_of_lt (by omega)
    rw [← Finset.sum_sdiff hsub, hzero, zero_add, Nat.sum_range_choose]

private lemma finrank_bchCode_zero_even_of_coset_bound {n m ℓ : ℕ} [NeZero n]
    (hcop : Nat.Coprime 2 n) (hℓ : 2 ≤ ℓ)
    (hodd : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * ℓ - 3 → Odd i →
      (i < n ∧ ZMod.IsCosetLeader n 2 (i : ZMod n)) ∧
        #(ZMod.cyclotomicCoset n 2 (i : ZMod n)) = m)
    {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β n) :
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) n β (2 * ℓ) 0) = n - 1 - (ℓ - 1) * m ∧
      1 + (ℓ - 1) * m ≤ n := by
  let f : ℕ → ZMod n := fun j ↦ ((2 * j + 1 : ℕ) : ZMod n)
  let S : Finset (ZMod n) := (Finset.range (ℓ - 1)).image f
  let T : Finset (ZMod n) := insert 0 S
  have hf_lt : ∀ j ∈ Finset.range (ℓ - 1), 2 * j + 1 < n := fun j hj ↦
    (hodd (2 * j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega) ⟨j, by omega⟩).1.1
  have hS_inj : Set.InjOn f (Finset.range (ℓ - 1) : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have hval := congrArg ZMod.val heq
    dsimp only [f] at hval
    rw [ZMod.val_natCast_of_lt (hf_lt j₁ hj₁), ZMod.val_natCast_of_lt (hf_lt j₂ hj₂)] at hval
    omega
  have h0_not_S : (0 : ZMod n) ∉ S := by
    rintro h0
    obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp h0
    have hval := congrArg ZMod.val hfj
    rw [ZMod.val_natCast_of_lt (hf_lt j hj), ZMod.val_zero] at hval
    omega
  have hsub1 : ∀ j < 2 * ℓ - 1, ∃ γ ∈ T,
      ((0 + (j : ℤ) : ℤ) : ZMod n) ∈ ZMod.cyclotomicCoset n (Fintype.card (ZMod 2)) γ := by
    intro j hj
    rw [ZMod.card 2, zero_add]
    by_cases hj0 : j = 0
    · subst hj0
      exact ⟨0, Finset.mem_insert_self _ _, by simp⟩
    · obtain ⟨e, k, hk_odd, hk_le, hjk⟩ := exists_odd_mul_two_pow j (by omega)
      obtain ⟨r, rfl⟩ := hk_odd
      have hr : r ∈ Finset.range (ℓ - 1) := Finset.mem_range.mpr (by omega)
      refine ⟨f r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hr), ?_⟩
      rw [ZMod.mem_cyclotomicCoset]
      refine ⟨e, ?_⟩
      simp only [Int.cast_natCast, f]
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod n) hjk
  have hsub2 : ∀ γ ∈ T, ∃ j < 2 * ℓ - 1,
      γ ∈ ZMod.cyclotomicCoset n (Fintype.card (ZMod 2)) ((0 + (j : ℤ) : ℤ) : ZMod n) := by
    intro γ hγ
    rw [ZMod.card 2]
    rcases Finset.mem_insert.mp hγ with rfl | hγS
    · exact ⟨0, by omega, by simp⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hγS
      have hr_lt : r < ℓ - 1 := Finset.mem_range.mp hr
      exact ⟨2 * r + 1, by omega, by simpa [f] using ZMod.self_mem_cyclotomicCoset n 2 (f r)⟩
  have hdisj :
      (T : Set (ZMod n)).PairwiseDisjoint (ZMod.cyclotomicCoset n (Fintype.card (ZMod 2))) := by
    rw [ZMod.card 2]
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    rcases Finset.mem_insert.mp hγ₁ with rfl | hγ₁S
    · rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop 0 γ₂ with heq | hdis
      · exfalso
        have hmem : γ₂ ∈ ZMod.cyclotomicCoset n 2 0 :=
          heq ▸ ZMod.self_mem_cyclotomicCoset n 2 γ₂
        rw [ZMod.cyclotomicCoset_zero, Finset.mem_singleton] at hmem
        exact hne hmem.symm
      · exact hdis
    · rcases Finset.mem_insert.mp hγ₂ with rfl | hγ₂S
      · rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop γ₁ 0 with heq | hdis
        · exfalso
          have hmem : γ₁ ∈ ZMod.cyclotomicCoset n 2 0 :=
            heq.symm ▸ ZMod.self_mem_cyclotomicCoset n 2 γ₁
          rw [ZMod.cyclotomicCoset_zero, Finset.mem_singleton] at hmem
          exact hne hmem
        · exact hdis
      · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hγ₁S
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hγ₂S
        have hr₁_lt : r₁ < ℓ - 1 := Finset.mem_range.mp hr₁
        have hr₂_lt : r₂ < ℓ - 1 := Finset.mem_range.mp hr₂
        have hlead₁ := (hodd (2 * r₁ + 1) (by omega) (by omega) ⟨r₁, by omega⟩).1
        have hlead₂ := (hodd (2 * r₂ + 1) (by omega) (by omega) ⟨r₂, by omega⟩).1
        have hrne : 2 * r₁ + 1 ≠ 2 * r₂ + 1 := fun h ↦ hne (by congr 1; omega)
        exact disjoint_cyclotomicCoset_of_isCosetLeader hcop hlead₁ hlead₂ hrne
  have hfr := finrank_bchCode_of_coset_reps (F := ZMod 2) (K := K) hβ (δ := 2 * ℓ) (b := 0)
    hsub1 hsub2 hdisj
  have hsum_card : ∑ γ ∈ T, #(ZMod.cyclotomicCoset n (Fintype.card (ZMod 2)) γ) =
      1 + (ℓ - 1) * m := by
    rw [ZMod.card 2, Finset.sum_insert h0_not_S, ZMod.cyclotomicCoset_zero, Finset.card_singleton,
      Finset.sum_image (fun x hx y hy h ↦ hS_inj hx hy h)]
    have hs : ∑ j ∈ Finset.range (ℓ - 1), #(ZMod.cyclotomicCoset n 2 (f j)) = (ℓ - 1) * m := by
      calc
        ∑ j ∈ Finset.range (ℓ - 1), #(ZMod.cyclotomicCoset n 2 (f j))
            = ∑ _j ∈ Finset.range (ℓ - 1), m := Finset.sum_congr rfl fun j hj ↦
              (hodd (2 * j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)
                ⟨j, by omega⟩).2
        _ = (ℓ - 1) * m := by simp
    omega
  have hle_n : 1 + (ℓ - 1) * m ≤ n := by
    have hcard_le := Finset.card_le_card
      (Finset.subset_univ (T.biUnion (ZMod.cyclotomicCoset n (Fintype.card (ZMod 2)))))
    rwa [Finset.card_biUnion hdisj, hsum_card, Finset.card_univ, ZMod.card n] at hcard_le
  rw [hsum_card] at hfr
  exact ⟨by rw [hfr]; omega, hle_n⟩

private lemma bchCode_optimal_of_coset_bound {s lam ℓ n : ℕ} [NeZero n]
    {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (hn_eq : n = (2 ^ s - 1) / lam)
    (hs : 3 ≤ s) (hlam1 : 1 ≤ lam) (hdvd : lam ∣ 2 ^ s - 1) (hlam_lt : lam < 2 ^ (s / 2))
    (hℓ : 2 ≤ ℓ) (hodd_bound : 2 * ℓ - 3 ≤ 2 ^ ((s + 1) / 2) / lam)
    {β : K} (hβ : IsPrimitiveRoot β n)
    (hsp : 2 ^ (1 + (ℓ - 1) * s) < hammingBallVolume 2 n ℓ) :
    let C := Coding.bchCode (ZMod 2) n β (2 * ℓ) 0
    Module.finrank (ZMod 2) C = n - 1 - (ℓ - 1) * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 2 * ℓ ∧
      IsDistanceOptimal C := by
  subst hn_eq
  dsimp only
  set n := (2 ^ s - 1) / lam
  set C := Coding.bchCode (ZMod 2) n β (2 * ℓ) 0
  have hcop : Nat.Coprime 2 n := secfinal_n_odd (by omega) hdvd
  have hlem := lem_secfinal hs hlam1 hdvd hlam_lt
  obtain ⟨hdim, hle_n⟩ := finrank_bchCode_zero_even_of_coset_bound hcop hℓ
    (fun i hi1 hi_le hi_odd ↦ hlem.2 i hi1 (hi_le.trans hodd_bound) hi_odd) hβ
  have hlt_n : 1 + (ℓ - 1) * s < n :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (hsp.trans_le (hammingBallVolume_two_le_two_pow n ℓ))
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank (ZMod 2) C = 0 := by rw [hbot, finrank_bot]
    rw [hdim] at h0
    have := Nat.sub_pos_of_lt hlt_n
    omega
  have hd_ge : 2 * ℓ ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist :=
    Coding.bch_le_hammingMinDist_bchCode (ZMod 2) hβ hC_ne
  have hsp' :
      Fintype.card (ZMod 2) ^ (Fintype.card (Fin n) - Module.finrank (ZMod 2) C) <
        hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin n)) ℓ := by
    rw [ZMod.card 2, Fintype.card_fin, hdim, Nat.sub_sub, Nat.sub_sub_self hle_n]
    exact hsp
  obtain ⟨hd_eq, hopt⟩ := isDistanceOptimal_of_sphere_packing_bound C ℓ hd_ge hsp'
  exact ⟨hdim, hd_eq, hopt⟩

/-- **Theorem 7.2 (`thm_infinite`)**: for `2 ≤ ℓ`, `1 ≤ lam`, `sThresh ℓ lam ≤ s` with
`lam ∣ 2 ^ s - 1`, and any primitive `n`-th root of unity `β : K` (`n = (2 ^ s - 1) / lam`) in a
field extension `K` of `ZMod 2`, `Coding.bchCode (ZMod 2) n β (2 * ℓ) 0` has parameters
`[n, n - 1 - (ℓ - 1) * s, 2 * ℓ]` and is distance-optimal with respect to the sphere-packing
bound. -/
theorem thm_infinite {ℓ lam s : ℕ} (hℓ : 2 ≤ ℓ) (hlam1 : 1 ≤ lam) (hs : sThresh ℓ lam ≤ s)
    (hdvd : lam ∣ 2 ^ s - 1) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β ((2 ^ s - 1) / lam)) :
    let n := (2 ^ s - 1) / lam
    let _ : NeZero n := ⟨(secfinal_n_pos_of_sThresh hs hdvd).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β (2 * ℓ) 0
    Module.finrank (ZMod 2) C = n - 1 - (ℓ - 1) * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 2 * ℓ ∧
      IsDistanceOptimal C := by
  dsimp only
  set n := (2 ^ s - 1) / lam
  have hs1 : sOne ℓ lam ≤ s := (le_max_left _ _).trans (sThresh_def ℓ lam ▸ hs)
  have hs2 : sTwo ℓ lam ≤ s := (le_max_right _ _).trans (sThresh_def ℓ lam ▸ hs)
  have h1_le_s : 1 ≤ s := (one_le_sTwo ℓ lam).trans hs2
  have h2_bound : (2 * ℓ - 1) * lam ≤ 2 ^ ((s + 1) / 2) :=
    (le_two_pow_sTwo ℓ lam).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h1_bound : 1 + ℓ * lam * aCoeffBound ℓ lam < 2 ^ ((s + 1) / 2) :=
    lt_of_lt_of_le (lt_two_pow_sOne ℓ lam) (Nat.pow_le_pow_right (by decide) (by omega))
  have hlam_lt : lam < 2 ^ (s / 2) := by
    have h3lam : 3 * lam ≤ 2 ^ ((s + 1) / 2) :=
      (Nat.mul_le_mul_right lam (by omega : 3 ≤ 2 * ℓ - 1)).trans h2_bound
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k + 1) / 2 = k by omega] at h3lam
      rw [show (k + k) / 2 = k by omega]
      omega
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ'] at h3lam
      rw [show (2 * k + 1) / 2 = k by omega]
      omega
  have hs3 : 3 ≤ s := by
    have h3 : 3 ≤ 2 ^ ((s + 1) / 2) :=
      (Nat.mul_le_mul (by omega : 3 ≤ 2 * ℓ - 1) hlam1).trans h2_bound
    by_contra hlt3
    rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl <;> simp at h3
  have ha_lt_n : ℓ * aCoeffBound ℓ lam < n := by
    have hlt_pow : 1 + ℓ * lam * aCoeffBound ℓ lam < 2 ^ s :=
      h1_bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul_lt : ℓ * aCoeffBound ℓ lam * lam < n * lam := by
      rw [Nat.div_mul_cancel hdvd]
      calc
        ℓ * aCoeffBound ℓ lam * lam = ℓ * lam * aCoeffBound ℓ lam := by ring
        _ < 2 ^ s - 1 := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) ha_lt_n
  have hpoly_pos : 0 < (errPoly ℓ lam).eval (n : ℤ) := by
    let P := errPoly ℓ lam
    have hsum_eq : P.eval (n : ℤ) =
        (n : ℤ) ^ ℓ + ∑ i ∈ Finset.range ℓ, P.coeff i * (n : ℤ) ^ i := by
      have hrep := Polynomial.as_sum_range_C_mul_X_pow P
      rw [errPoly_natDegree hℓ] at hrep
      conv_lhs => rw [hrep]
      rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Finset.sum_range_succ]
      have hlc : P.coeff ℓ = 1 := by
        have hmon : P.Monic := errPoly_monic hℓ
        rwa [Polynomial.Monic, Polynomial.leadingCoeff, errPoly_natDegree hℓ] at hmon
      rw [hlc, one_mul, add_comm]
    have htail_ge :
        -(ℓ : ℤ) * (aCoeffBound ℓ lam : ℤ) * (n : ℤ) ^ (ℓ - 1) ≤
          ∑ i ∈ Finset.range ℓ, P.coeff i * (n : ℤ) ^ i := by
      have hsum_neg :
          -(ℓ : ℤ) * (aCoeffBound ℓ lam : ℤ) * (n : ℤ) ^ (ℓ - 1) =
            ∑ _i ∈ Finset.range ℓ, -((aCoeffBound ℓ lam : ℤ) * (n : ℤ) ^ (ℓ - 1)) := by
        simp [Finset.sum_const]; ring
      rw [hsum_neg]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_lt : i < ℓ := Finset.mem_range.mp hi
      have hcoeff_ge : -(aCoeffBound ℓ lam : ℤ) ≤ P.coeff i := by
        have hnat : (P.coeff i).natAbs ≤ aCoeffBound ℓ lam := natAbs_coeff_errPoly_le hi_lt
        omega
      have hn_pow_le : (n : ℤ) ^ i ≤ (n : ℤ) ^ (ℓ - 1) := by
        exact_mod_cast Nat.pow_le_pow_right hn_pos (by omega)
      have h1 : -((aCoeffBound ℓ lam : ℤ) * (n : ℤ) ^ i) ≤ P.coeff i * (n : ℤ) ^ i := by
        have := mul_le_mul_of_nonneg_right hcoeff_ge (by positivity : 0 ≤ (n : ℤ) ^ i)
        linarith
      have h2 : -((aCoeffBound ℓ lam : ℤ) * (n : ℤ) ^ (ℓ - 1)) ≤
          -((aCoeffBound ℓ lam : ℤ) * (n : ℤ) ^ i) := by
        have := mul_le_mul_of_nonneg_left hn_pow_le (by positivity : 0 ≤ (aCoeffBound ℓ lam : ℤ))
        linarith
      exact h2.trans h1
    have hsub_pos : 0 < (n : ℤ) - (ℓ : ℤ) * (aCoeffBound ℓ lam : ℤ) := by
      have : (ℓ : ℤ) * (aCoeffBound ℓ lam : ℤ) < (n : ℤ) := by exact_mod_cast ha_lt_n
      linarith
    have hprod_pos : 0 < ((n : ℤ) - (ℓ : ℤ) * (aCoeffBound ℓ lam : ℤ)) * (n : ℤ) ^ (ℓ - 1) :=
      mul_pos hsub_pos (by positivity)
    have hnl : (n : ℤ) ^ ℓ = (n : ℤ) * (n : ℤ) ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
    linarith
  have hsp : 2 ^ (1 + (ℓ - 1) * s) < hammingBallVolume 2 n ℓ := by
    rw [errPoly_eval_natCast] at hpoly_pos
    have hdiff_pos : 0 < ∑ i ∈ Finset.range (ℓ + 1), (n.choose i : ℤ) -
        2 * ((lam : ℤ) * (n : ℤ) + 1) ^ (ℓ - 1) :=
      pos_of_mul_pos_right hpoly_pos (by exact_mod_cast (Nat.factorial_pos ℓ).le)
    have hlam_n : lam * n + 1 = 2 ^ s := by
      rw [mul_comm, Nat.div_mul_cancel hdvd, Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide))]
    have hpow_eq : (2 : ℤ) * ((lam : ℤ) * (n : ℤ) + 1) ^ (ℓ - 1) =
        ((2 ^ (1 + (ℓ - 1) * s) : ℕ) : ℤ) := by
      exact_mod_cast show 2 * (lam * n + 1) ^ (ℓ - 1) = 2 ^ (1 + (ℓ - 1) * s) by
        rw [hlam_n, ← pow_mul, mul_comm s (ℓ - 1), ← pow_succ']
        congr 1; omega
    have hvol_eq : ((hammingBallVolume 2 n ℓ : ℕ) : ℤ) =
        ∑ i ∈ Finset.range (ℓ + 1), (n.choose i : ℤ) := by
      rw [hammingBallVolume_def]; push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hpow_eq, ← hvol_eq] at hdiff_pos
    exact_mod_cast sub_pos.mp hdiff_pos
  have hodd_bound : 2 * ℓ - 3 ≤ 2 ^ ((s + 1) / 2) / lam := by
    have := (Nat.le_div_iff_mul_le hlam1).mpr h2_bound
    omega
  have : NeZero n := ⟨(secfinal_n_pos_of_sThresh hs hdvd).ne'⟩
  exact bchCode_optimal_of_coset_bound rfl hs3 hlam1 hdvd hlam_lt hℓ hodd_bound hβ hsp

/-- **Infinite-family corollary**: for every `ℓ ≥ 2`, odd `lam`, and bound `M`, there exist
`s ≥ M` with `lam ∣ 2 ^ s - 1` and a primitive `((2 ^ s - 1) / lam)`-th root of unity
`β : GaloisField 2 s` such that `Coding.bchCode (ZMod 2) ((2 ^ s - 1) / lam) β (2 * ℓ) 0` has
parameters `[n, n - 1 - (ℓ - 1) * s, 2 * ℓ]` and is distance-optimal with respect to the
sphere-packing bound. -/
theorem exists_infinite_family_distanceOptimal_of_odd_lam {ℓ lam : ℕ} (hℓ : 2 ≤ ℓ)
    (hlam : Odd lam) (M : ℕ) :
    ∃ s : ℕ, M ≤ s ∧ lam ∣ 2 ^ s - 1 ∧
      ∃ (_ : NeZero ((2 ^ s - 1) / lam)) (β : GaloisField 2 s),
        IsPrimitiveRoot β ((2 ^ s - 1) / lam) ∧
        let n := (2 ^ s - 1) / lam
        let C := Coding.bchCode (ZMod 2) n β (2 * ℓ) 0
        Module.finrank (ZMod 2) C = n - 1 - (ℓ - 1) * s ∧
          (C : Set (Fin n → ZMod 2)).hammingMinDist = 2 * ℓ ∧
          IsDistanceOptimal C := by
  have hlam1 : 1 ≤ lam := hlam.pos
  have htot_pos : 0 < lam.totient := Nat.totient_pos.mpr hlam1
  let k : ℕ := max M (sThresh ℓ lam) + 1
  let s : ℕ := k * lam.totient
  have hk_ge : max M (sThresh ℓ lam) ≤ s :=
    (show max M (sThresh ℓ lam) ≤ k * 1 by omega).trans (Nat.mul_le_mul_left k htot_pos)
  have hs_M : M ≤ s := (le_max_left _ _).trans hk_ge
  have hs_thresh : sThresh ℓ lam ≤ s := (le_max_right _ _).trans hk_ge
  have hs1 : 1 ≤ s :=
    (one_le_sTwo ℓ lam).trans ((le_max_right _ _).trans (sThresh_def ℓ lam ▸ hs_thresh))
  have hdvd : lam ∣ 2 ^ s - 1 := by
    have hmodk : (2 ^ lam.totient) ^ k ≡ 1 ^ k [MOD lam] :=
      (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hlam)).pow k
    rw [← pow_mul, mul_comm lam.totient k, one_pow] at hmodk
    have hdvd_z : (lam : ℤ) ∣ (2 ^ s : ℤ) - 1 := Nat.modEq_iff_dvd.mp hmodk.symm
    rw [show (2 ^ s : ℤ) - 1 = ((2 ^ s - 1 : ℕ) : ℤ) by
      rw [Nat.cast_sub (Nat.one_le_pow s 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one]] at hdvd_z
    exact Int.ofNat_dvd.mp hdvd_z
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_secfinal_galoisField hs1 hdvd
  exact ⟨s, hs_M, hdvd, ⟨(secfinal_n_pos_of_sThresh hs_thresh hdvd).ne'⟩, β, hβ,
    thm_infinite hℓ hlam1 hs_thresh hdvd hβ⟩

end Section7Thresholds

/-! ### 3. Table 1 (`lam = 1`, `ℓ = 2..10`), threshold sharpness, and `s = 4, ℓ = 3` cosets -/

section TableOne

/-- Monotonicity criterion for Table 1 (`lam = 1`, `n = 2 ^ s - 1`): if `ℓ ≥ 2` satisfies the
coset and volume conditions at `s₀`, then `Coding.bchCode (ZMod 2) (2 ^ s - 1) β (2 * ℓ) 0` has
parameters `[2 ^ s - 1, 2 ^ s - 2 - (ℓ - 1) * s, 2 * ℓ]` and is distance-optimal for every
`s ≥ s₀`. -/
theorem distanceOptimal_mersenne_of_base {ℓ s₀ s : ℕ} (hℓ : 2 ≤ ℓ)
    (hcoset : 2 * ℓ - 3 ≤ 2 ^ ((s₀ + 1) / 2))
    (hle_u₀ : 2 * ℓ ≤ 2 ^ s₀)
    (hvol₀ : 2 * ℓ.factorial * (2 ^ s₀) ^ (ℓ - 1) < ∏ j ∈ Finset.range ℓ, (2 ^ s₀ - j))
    (hs : s₀ ≤ s)
    {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos_of_base hℓ hle_u₀ hs).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β (2 * ℓ) 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - (ℓ - 1) * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 2 * ℓ ∧
      IsDistanceOptimal C := by
  dsimp only
  set u₀ := 2 ^ s₀
  set u := 2 ^ s
  set n := u - 1
  have hu₀_le_u : u₀ ≤ u := Nat.pow_le_pow_right (by decide) hs
  have hs₀_3 : 3 ≤ s₀ := by
    have hprod_le : ∏ j ∈ Finset.range ℓ, (u₀ - j) ≤ u₀ * u₀ ^ (ℓ - 1) := by
      have h1 : ∏ j ∈ Finset.range ℓ, (u₀ - j) ≤ u₀ ^ ℓ :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
          fun j _ ↦ Nat.sub_le u₀ j).trans_eq (by simp)
      have h2 : u₀ ^ ℓ = u₀ * u₀ ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega, pow_add, pow_one]
      exact h1.trans_eq h2
    have h2fac_lt : 2 * ℓ.factorial < u₀ := Nat.lt_of_mul_lt_mul_right (hvol₀.trans_le hprod_le)
    have h2f : 2 ≤ ℓ.factorial := (by decide : 2 ≤ Nat.factorial 2).trans (Nat.factorial_le hℓ)
    by_contra hlt3
    have hu₀_le4 : u₀ ≤ 4 :=
      (Nat.pow_le_pow_right (by decide) (by omega : s₀ ≤ 2)).trans (by decide)
    omega
  have hs3 : 3 ≤ s := hs₀_3.trans hs
  have h1_lt_half : 1 < 2 ^ (s / 2) := (by decide : 1 < 2 ^ 1).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hodd_bound : 2 * ℓ - 3 ≤ 2 ^ ((s + 1) / 2) / 1 := by
    rw [Nat.div_one]
    exact hcoset.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod_mono :
      u ^ (ℓ - 1) * (∏ j ∈ Finset.range ℓ, (u₀ - j)) ≤
        u₀ ^ (ℓ - 1) * (∏ j ∈ Finset.range ℓ, (u - j)) := by
    have hsplit : ∀ x : ℕ, ∏ j ∈ Finset.range ℓ, (x - j) =
        x * ∏ j ∈ Finset.range (ℓ - 1), (x - (j + 1)) := fun x ↦ by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, Finset.prod_range_succ']
      simp [mul_comm]
    rw [hsplit u₀, hsplit u]
    have hrest :
        u ^ (ℓ - 1) * (∏ j ∈ Finset.range (ℓ - 1), (u₀ - (j + 1))) ≤
          u₀ ^ (ℓ - 1) * (∏ j ∈ Finset.range (ℓ - 1), (u - (j + 1))) := by
      have hterm : ∀ j ∈ Finset.range (ℓ - 1), u * (u₀ - (j + 1)) ≤ u₀ * (u - (j + 1)) := by
        intro j hj
        have hj_lt : j < ℓ - 1 := Finset.mem_range.mp hj
        zify [show j + 1 ≤ u₀ by omega, show j + 1 ≤ u by omega]
        have hu_ge : (u₀ : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu₀_le_u
        nlinarith
      simpa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] using
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) hterm
    calc
      u ^ (ℓ - 1) * (u₀ * ∏ j ∈ Finset.range (ℓ - 1), (u₀ - (j + 1)))
          = u₀ * (u ^ (ℓ - 1) * ∏ j ∈ Finset.range (ℓ - 1), (u₀ - (j + 1))) := by ring
      _ ≤ u * (u₀ ^ (ℓ - 1) * ∏ j ∈ Finset.range (ℓ - 1), (u - (j + 1))) :=
          Nat.mul_le_mul hu₀_le_u hrest
      _ = u₀ ^ (ℓ - 1) * (u * ∏ j ∈ Finset.range (ℓ - 1), (u - (j + 1))) := by ring
  have hvol_u : 2 * ℓ.factorial * u ^ (ℓ - 1) < ∏ j ∈ Finset.range ℓ, (u - j) := by
    have hu_pos : 0 < u ^ (ℓ - 1) := by positivity
    refine Nat.lt_of_mul_lt_mul_left (a := u₀ ^ (ℓ - 1)) ?_
    calc
      u₀ ^ (ℓ - 1) * (2 * ℓ.factorial * u ^ (ℓ - 1))
          = u ^ (ℓ - 1) * (2 * ℓ.factorial * u₀ ^ (ℓ - 1)) := by ring
      _ < u ^ (ℓ - 1) * (∏ j ∈ Finset.range ℓ, (u₀ - j)) :=
          Nat.mul_lt_mul_of_pos_left hvol₀ hu_pos
      _ ≤ u₀ ^ (ℓ - 1) * (∏ j ∈ Finset.range ℓ, (u - j)) := hprod_mono
  have hsp : 2 ^ (1 + (ℓ - 1) * s) < hammingBallVolume 2 n ℓ := by
    have hball_ge : u.choose ℓ ≤ hammingBallVolume 2 n ℓ := by
      have hu_eq : n + 1 = u := Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide))
      have hpas : n.choose (ℓ - 1) + n.choose ℓ = u.choose ℓ := by
        have h := Nat.choose_succ_succ n (ℓ - 1)
        rw [Nat.succ_eq_add_one, show (ℓ - 1).succ = ℓ by omega, hu_eq] at h
        exact h.symm
      rw [← hpas, hammingBallVolume_def]
      have hsub : ({ℓ - 1, ℓ} : Finset ℕ) ⊆ Finset.range (ℓ + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; omega
      calc
        n.choose (ℓ - 1) + n.choose ℓ
            = ∑ j ∈ ({ℓ - 1, ℓ} : Finset ℕ), n.choose j * (2 - 1) ^ j := by
              rw [Finset.sum_pair (by omega)]; simp
        _ ≤ ∑ j ∈ Finset.range (ℓ + 1), n.choose j * (2 - 1) ^ j :=
              Finset.sum_le_sum_of_subset hsub
    have hdesc : ℓ.factorial * u.choose ℓ = ∏ j ∈ Finset.range ℓ, (u - j) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hpow_eq : 2 * u ^ (ℓ - 1) = 2 ^ (1 + (ℓ - 1) * s) := by
      dsimp only [u]; rw [← pow_mul, mul_comm s (ℓ - 1), ← pow_succ']; congr 1; omega
    refine Nat.lt_of_mul_lt_mul_left (a := ℓ.factorial) ?_
    calc
      ℓ.factorial * 2 ^ (1 + (ℓ - 1) * s) = 2 * ℓ.factorial * u ^ (ℓ - 1) := by
          rw [← hpow_eq]; ring
      _ < ∏ j ∈ Finset.range ℓ, (u - j) := hvol_u
      _ = ℓ.factorial * u.choose ℓ := hdesc.symm
      _ ≤ ℓ.factorial * hammingBallVolume 2 n ℓ := Nat.mul_le_mul_left ℓ.factorial hball_ge
  have : NeZero n := ⟨(mersenne_n_pos_of_base hℓ hle_u₀ hs).ne'⟩
  have hmain := bchCode_optimal_of_coset_bound (lam := 1) (Nat.div_one n).symm hs3 (by decide)
    (one_dvd _) h1_lt_half hℓ hodd_bound hβ hsp
  dsimp only at hmain
  rwa [Nat.sub_sub, show 1 + (ℓ - 1) * s = 2 - 1 + (ℓ - 1) * s by rfl, ← Nat.sub_sub] at hmain

private lemma not_spherePacking_mersenne_of_sq_add_le {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m)
    (hle : (2 ^ m) ^ 2 + ∑ i ∈ Finset.range (ℓ - 1), ℓ.factorial / i.factorial ≤
      2 * ℓ.factorial * 2 ^ m) :
    ¬ (2 ^ (1 + (ℓ - 1) * m) < hammingBallVolume 2 (2 ^ m - 1) ℓ) := by
  set u := 2 ^ m
  set n := u - 1
  have hu2 : 2 ≤ u := two_pow_ge_two hm
  have hnu : n + 1 = u := Nat.sub_add_cancel (by omega)
  have hvol_split : hammingBallVolume 2 n ℓ =
      u.choose ℓ + ∑ i ∈ Finset.range (ℓ - 1), n.choose i := by
    rw [hammingBallVolume_def]
    have hsum1 : ∑ j ∈ Finset.range (ℓ + 1), n.choose j * (2 - 1) ^ j =
        ∑ j ∈ Finset.range (ℓ + 1), n.choose j := Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hsum1, show ℓ + 1 = (ℓ - 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpas : n.choose (ℓ - 1) + n.choose (ℓ - 1 + 1) = u.choose ℓ := by
      have h := Nat.choose_succ_succ n (ℓ - 1)
      rw [Nat.succ_eq_add_one, show (ℓ - 1).succ = ℓ by omega, hnu] at h
      rw [show ℓ - 1 + 1 = ℓ by omega]
      exact h.symm
    omega
  have hfac_u : ℓ.factorial * u.choose ℓ ≤ u ^ ℓ := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow u ℓ
  have hfac_low : ℓ.factorial * ∑ i ∈ Finset.range (ℓ - 1), n.choose i ≤
      (∑ i ∈ Finset.range (ℓ - 1), ℓ.factorial / i.factorial) * u ^ (ℓ - 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < ℓ - 1 := Finset.mem_range.mp hi
    have hdvd : i.factorial ∣ ℓ.factorial := Nat.factorial_dvd_factorial (by omega)
    calc
      ℓ.factorial * n.choose i = (ℓ.factorial / i.factorial) * (i.factorial * n.choose i) := by
        rw [← mul_assoc, Nat.div_mul_cancel hdvd]
      _ = (ℓ.factorial / i.factorial) * n.descFactorial i := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ (ℓ.factorial / i.factorial) * n ^ i :=
        Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n i)
      _ ≤ (ℓ.factorial / i.factorial) * u ^ (ℓ - 2) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.sub_le u 1) i).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
  have hmul_le : ℓ.factorial * hammingBallVolume 2 n ℓ ≤
      ℓ.factorial * 2 ^ (1 + (ℓ - 1) * m) := by
    have hu_sq : u ^ ℓ = u ^ 2 * u ^ (ℓ - 2) := by rw [← pow_add]; congr 1; omega
    have hu_one : 2 * ℓ.factorial * u * u ^ (ℓ - 2) = ℓ.factorial * (2 * u ^ (ℓ - 1)) := by
      have hu_p : u * u ^ (ℓ - 2) = u ^ (ℓ - 1) := by rw [← pow_succ']; congr 1; omega
      calc
        2 * ℓ.factorial * u * u ^ (ℓ - 2) = 2 * ℓ.factorial * (u * u ^ (ℓ - 2)) := by ring
        _ = ℓ.factorial * (2 * u ^ (ℓ - 1)) := by rw [hu_p]; ring
    have hpow_eq : 2 * u ^ (ℓ - 1) = 2 ^ (1 + (ℓ - 1) * m) := by
      dsimp only [u]; rw [← pow_mul, mul_comm m (ℓ - 1), ← pow_succ']; congr 1; omega
    calc
      ℓ.factorial * hammingBallVolume 2 n ℓ
          = ℓ.factorial * u.choose ℓ + ℓ.factorial * ∑ i ∈ Finset.range (ℓ - 1), n.choose i := by
            rw [hvol_split, mul_add]
      _ ≤ u ^ ℓ + (∑ i ∈ Finset.range (ℓ - 1), ℓ.factorial / i.factorial) * u ^ (ℓ - 2) :=
            Nat.add_le_add hfac_u hfac_low
      _ = (u ^ 2 + ∑ i ∈ Finset.range (ℓ - 1), ℓ.factorial / i.factorial) * u ^ (ℓ - 2) := by
            rw [hu_sq, add_mul]
      _ ≤ (2 * ℓ.factorial * u) * u ^ (ℓ - 2) := Nat.mul_le_mul_right _ hle
      _ = ℓ.factorial * 2 ^ (1 + (ℓ - 1) * m) := by rw [hu_one, hpow_eq]
  exact not_lt_of_ge (Nat.le_of_mul_le_mul_left hmul_le (Nat.factorial_pos ℓ))

/-- Table 1, row `ℓ = 2`: `s_tab = 3`. -/
theorem tableOne_ell2 {s : ℕ} (hs : 3 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 4 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 4 ∧ IsDistanceOptimal C := by
  simpa using distanceOptimal_mersenne_of_base (ℓ := 2) (s₀ := 3) (by decide) (by decide)
    (by decide) (by decide) hs hβ

/-- Sharpness of Table 1, row `ℓ = 2` at `s = 2`. -/
theorem tableOne_ell2_sharp :
    ¬ (2 ^ (1 + (2 - 1) * (3 - 1)) < hammingBallVolume 2 (2 ^ (3 - 1) - 1) 2) := by
  rw [show 2 ^ (3 - 1) - 1 = 3 by decide, hammingBallVolume_two_two]; decide

/-- Table 1, row `ℓ = 3`: `s_tab = 4`. -/
theorem tableOne_ell3 {s : ℕ} (hs : 4 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 6 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - 2 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 6 ∧ IsDistanceOptimal C := by
  simpa using distanceOptimal_mersenne_of_base (ℓ := 3) (s₀ := 4) (by decide) (by decide)
    (by decide) (by decide) hs hβ

/-- Sharpness of Table 1, row `ℓ = 3` at `s = 3`. -/
theorem tableOne_ell3_sharp :
    ¬ (2 ^ (1 + (3 - 1) * (4 - 1)) < hammingBallVolume 2 (2 ^ (4 - 1) - 1) 3) :=
  not_spherePacking_mersenne_of_sq_add_le (by decide) (by decide) (by decide)

/-- Table 1, row `ℓ = 4`: `s_tab = 6`. -/
theorem tableOne_ell4 {s : ℕ} (hs : 6 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 8 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - 3 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 8 ∧ IsDistanceOptimal C := by
  simpa using distanceOptimal_mersenne_of_base (ℓ := 4) (s₀ := 6) (by decide) (by decide)
    (by decide) (by norm_num [Finset.prod_range_succ]) hs hβ

/-- Sharpness of Table 1, row `ℓ = 4` at `s = 5`. -/
theorem tableOne_ell4_sharp :
    ¬ (2 ^ (1 + (4 - 1) * (6 - 1)) < hammingBallVolume 2 (2 ^ (6 - 1) - 1) 4) :=
  not_spherePacking_mersenne_of_sq_add_le (by decide) (by decide) (by decide)

/-- Table 1, row `ℓ = 5`: `s_tab = 8`. -/
theorem tableOne_ell5 {s : ℕ} (hs : 8 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 10 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - 4 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 10 ∧ IsDistanceOptimal C := by
  simpa using distanceOptimal_mersenne_of_base (ℓ := 5) (s₀ := 8) (by decide) (by decide)
    (by decide) (by norm_num [Finset.prod_range_succ]) hs hβ

/-- Sharpness of Table 1, row `ℓ = 5` at `s = 7`. -/
theorem tableOne_ell5_sharp :
    ¬ (2 ^ (1 + (5 - 1) * (8 - 1)) < hammingBallVolume 2 (2 ^ (8 - 1) - 1) 5) :=
  not_spherePacking_mersenne_of_sq_add_le (by decide) (by decide) (by decide)

/-- Table 1, row `ℓ = 6`: `s_tab = 11`. -/
theorem tableOne_ell6 {s : ℕ} (hs : 11 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 12 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - 5 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 12 ∧ IsDistanceOptimal C := by
  simpa using distanceOptimal_mersenne_of_base (ℓ := 6) (s₀ := 11) (by decide) (by decide)
    (by decide) (by norm_num [Finset.prod_range_succ]) hs hβ

/-- Sharpness of Table 1, row `ℓ = 6` at `s = 10`. -/
theorem tableOne_ell6_sharp :
    ¬ (2 ^ (1 + (6 - 1) * (11 - 1)) < hammingBallVolume 2 (2 ^ (11 - 1) - 1) 6) :=
  not_spherePacking_mersenne_of_sq_add_le (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ])

/-- Table 1, row `ℓ = 7`: `s_tab = 14`. -/
theorem tableOne_ell7 {s : ℕ} (hs : 14 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 14 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - 6 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 14 ∧ IsDistanceOptimal C := by
  simpa using distanceOptimal_mersenne_of_base (ℓ := 7) (s₀ := 14) (by decide) (by decide)
    (by decide) (by norm_num [Finset.prod_range_succ]) hs hβ

/-- Sharpness of Table 1, row `ℓ = 7` at `s = 13`. -/
theorem tableOne_ell7_sharp :
    ¬ (2 ^ (1 + (7 - 1) * (14 - 1)) < hammingBallVolume 2 (2 ^ (14 - 1) - 1) 7) :=
  not_spherePacking_mersenne_of_sq_add_le (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ])

/-- Table 1, row `ℓ = 8`: `s_tab = 17`. -/
theorem tableOne_ell8 {s : ℕ} (hs : 17 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 16 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - 7 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 16 ∧ IsDistanceOptimal C := by
  simpa using distanceOptimal_mersenne_of_base (ℓ := 8) (s₀ := 17) (by decide) (by decide)
    (by decide) (by norm_num [Finset.prod_range_succ]) hs hβ

/-- Sharpness of Table 1, row `ℓ = 8` at `s = 16`. -/
theorem tableOne_ell8_sharp :
    ¬ (2 ^ (1 + (8 - 1) * (17 - 1)) < hammingBallVolume 2 (2 ^ (17 - 1) - 1) 8) :=
  not_spherePacking_mersenne_of_sq_add_le (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ])

/-- Table 1, row `ℓ = 9`: `s_tab = 20`. -/
theorem tableOne_ell9 {s : ℕ} (hs : 20 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 18 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - 8 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 18 ∧ IsDistanceOptimal C := by
  simpa using distanceOptimal_mersenne_of_base (ℓ := 9) (s₀ := 20) (by decide) (by decide)
    (by decide) (by norm_num [Finset.prod_range_succ]) hs hβ

/-- Sharpness of Table 1, row `ℓ = 9` at `s = 19`. -/
theorem tableOne_ell9_sharp :
    ¬ (2 ^ (1 + (9 - 1) * (20 - 1)) < hammingBallVolume 2 (2 ^ (20 - 1) - 1) 9) :=
  not_spherePacking_mersenne_of_sq_add_le (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ])

/-- Table 1, row `ℓ = 10`: `s_tab = 23`. -/
theorem tableOne_ell10 {s : ℕ} (hs : 23 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ s - 1)) :
    let n := 2 ^ s - 1
    let _ : NeZero n := ⟨(mersenne_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 20 0
    Module.finrank (ZMod 2) C = 2 ^ s - 2 - 9 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 20 ∧ IsDistanceOptimal C := by
  simpa using distanceOptimal_mersenne_of_base (ℓ := 10) (s₀ := 23) (by decide) (by decide)
    (by decide) (by norm_num [Finset.prod_range_succ]) hs hβ

/-- Sharpness of Table 1, row `ℓ = 10` at `s = 22`. -/
theorem tableOne_ell10_sharp :
    ¬ (2 ^ (1 + (10 - 1) * (23 - 1)) < hammingBallVolume 2 (2 ^ (23 - 1) - 1) 10) :=
  not_spherePacking_mersenne_of_sq_add_le (by decide) (by decide)
    (by norm_num [Finset.sum_range_succ])

/-- Explicit `s = 4, ℓ = 3` (`n = 15`) coset verification: `C_1 = {1, 2, 4, 8}` and
`C_3 = {3, 6, 12, 9}` in `ZMod 15` with coset leaders `1, 3` and cardinality `4`. -/
theorem example_mersenne_s4_cosets :
    ZMod.cyclotomicCoset 15 2 (1 : ZMod 15) = {1, 2, 4, 8} ∧
      ZMod.cyclotomicCoset 15 2 (3 : ZMod 15) = {3, 6, 12, 9} ∧
      (1 < 15 ∧ ZMod.IsCosetLeader 15 2 (1 : ZMod 15)) ∧
      (3 < 15 ∧ ZMod.IsCosetLeader 15 2 (3 : ZMod 15)) ∧
      #(ZMod.cyclotomicCoset 15 2 (1 : ZMod 15)) = 4 ∧
      #(ZMod.cyclotomicCoset 15 2 (3 : ZMod 15)) = 4 := by
  have hord : orderOf ((2 : ℕ) : ZMod 15) = 4 := by
    simpa using orderOf_two_secfinal (s := 4) (lam := 1) (by decide) (by decide) (one_dvd _)
      (by decide)
  have hc1 : ZMod.cyclotomicCoset 15 2 (1 : ZMod 15) = {1, 2, 4, 8} := by
    rw [ZMod.cyclotomicCoset_eq_image_range_orderOf (by decide : Nat.Coprime 2 15), hord]
    decide
  have hc3 : ZMod.cyclotomicCoset 15 2 (3 : ZMod 15) = {3, 6, 12, 9} := by
    rw [ZMod.cyclotomicCoset_eq_image_range_orderOf (by decide : Nat.Coprime 2 15), hord]
    decide
  refine ⟨hc1, hc3, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_, ?_⟩
  · rw [ZMod.isCosetLeader_iff, hc1]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl) <;> decide
  · rw [ZMod.isCosetLeader_iff, hc3]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl) <;> decide
  · rw [hc1]; decide
  · rw [hc3]; decide

/-- Explicit `s = 4, ℓ = 3` (`n = 15`) distance-optimal `[15, 6, 6]` BCH code witness in
`GaloisField 2 4`. -/
theorem example_mersenne_s4_ell3_galoisField :
    ∃ β : GaloisField 2 4, IsPrimitiveRoot β 15 ∧
      let C := Coding.bchCode (ZMod 2) 15 β 6 0
      Module.finrank (ZMod 2) C = 6 ∧
        (C : Set (Fin 15 → ZMod 2)).hammingMinDist = 6 ∧ IsDistanceOptimal C := by
  obtain ⟨β, hβ⟩ :=
    exists_isPrimitiveRoot_secfinal_galoisField (s := 4) (lam := 1) (by decide) (one_dvd _)
  rw [show (2 ^ 4 - 1) / 1 = 15 by decide] at hβ
  have hmain := tableOne_ell3 (s := 4) le_rfl hβ
  dsimp only at hmain ⊢
  refine ⟨β, hβ, ?_⟩
  simpa [show 2 ^ 4 - 1 = 15 by decide, show 2 ^ 4 - 2 - 2 * 4 = 6 by decide] using hmain

end TableOne

/-! ### 4. Section 9 sphere-packing negative remarks -/

section Section9NegativeRemarks

private lemma hammingBallVolume_two_le_of_base {n ℓ₀ B : ℕ}
    (hbase : hammingBallVolume 2 n ℓ₀ ≤ 2 ^ (1 + B * (ℓ₀ - 1)))
    (hn_bound : n + 1 ≤ 2 ^ B) (hℓ₀ : 1 ≤ ℓ₀) :
    ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → hammingBallVolume 2 n ℓ ≤ 2 ^ (1 + B * (ℓ - 1)) := by
  intro ℓ hℓ
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    rw [hammingBallVolume_succ, hammingSphereVolume_def, show 2 - 1 = 1 by decide, one_pow, mul_one]
    have hk1 : n.choose (k + 1) ≤ n * n.choose k := by
      have hsucc := Nat.choose_succ_right_eq n k
      calc
        n.choose (k + 1) ≤ (k + 1) * n.choose (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ = n.choose k * (n - k) := by rw [mul_comm, hsucc]
        _ ≤ n.choose k * n := Nat.mul_le_mul_left _ (Nat.sub_le n k)
        _ = n * n.choose k := mul_comm _ _
    have hk_le : n.choose k ≤ hammingBallVolume 2 n k := by
      rw [hammingBallVolume_def]
      simpa using Finset.single_le_sum (f := fun j ↦ n.choose j * (2 - 1) ^ j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : k < k + 1))
    have hstep : hammingBallVolume 2 n k + n.choose (k + 1) ≤
        (n + 1) * hammingBallVolume 2 n k := by
      calc
        hammingBallVolume 2 n k + n.choose (k + 1)
            ≤ hammingBallVolume 2 n k + n * n.choose k := Nat.add_le_add_left hk1 _
        _ ≤ hammingBallVolume 2 n k + n * hammingBallVolume 2 n k :=
            Nat.add_le_add_left (Nat.mul_le_mul_left n hk_le) _
        _ = (n + 1) * hammingBallVolume 2 n k := by ring
    have hexp : B + (1 + B * (k - 1)) = 1 + B * (k + 1 - 1) := by
      have hk1' : 1 ≤ k := hℓ₀.trans hk
      rw [Nat.add_sub_cancel]
      zify [hk1']
      ring
    calc
      hammingBallVolume 2 n k + n.choose (k + 1)
          ≤ (n + 1) * hammingBallVolume 2 n k := hstep
      _ ≤ 2 ^ B * 2 ^ (1 + B * (k - 1)) := Nat.mul_le_mul hn_bound ih
      _ = 2 ^ (1 + B * (k + 1 - 1)) := by rw [← pow_add, hexp]

private lemma typeOne_n_lt {s : ℕ} (hs : 1 ≤ s) :
    (2 ^ (2 * s) + 1) * (2 ^ s - 1) < 2 ^ (3 * s) := by
  have h2s : 2 ≤ 2 ^ s := two_pow_ge_two hs
  zify [Nat.one_le_pow s 2 (by decide), Nat.one_le_pow (3 * s) 2 (by decide)]
  rw [show 2 * s = s + s by omega, pow_add, show 3 * s = s + s + s by omega, pow_add, pow_add]
  have h2s_z : (2 : ℤ) ≤ (2 : ℤ) ^ s := by exact_mod_cast h2s
  nlinarith

/-- Section 9 negative remark (Type 1, `ℓ = 4`): for `1 ≤ s` and `n = (2 ^ (2 * s) + 1) *
(2 ^ s - 1)`, `hammingBallVolume 2 n 4 ≤ 2 ^ (1 + 12 * s)`. -/
theorem hammingBallVolume_typeOne_four_le {s : ℕ} (hs : 1 ≤ s) :
    hammingBallVolume 2 ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) 4 ≤ 2 ^ (1 + 12 * s) := by
  set n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
  have hn5 : 5 ≤ n := by
    have h4s : 4 ≤ 2 ^ (2 * s) :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2s : 2 ≤ 2 ^ s := two_pow_ge_two hs
    exact (by decide : 5 ≤ 5 * 1).trans (Nat.mul_le_mul (by omega) (by omega : 1 ≤ 2 ^ s - 1))
  have hn_lt : n < 2 ^ (3 * s) := typeOne_n_lt hs
  have h24_sum : 24 * hammingBallVolume 2 n 4 ≤ 24 + 24 * n + 12 * n ^ 2 + 4 * n ^ 3 + n ^ 4 := by
    rw [hammingBallVolume_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, show 2 - 1 = 1 by decide, one_pow, mul_one]
    have h2 : 2 * n.choose 2 ≤ n ^ 2 := by
      calc 2 * n.choose 2 = Nat.factorial 2 * n.choose 2 := rfl
      _ = n.descFactorial 2 := (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
      _ ≤ n ^ 2 := Nat.descFactorial_le_pow n 2
    have h3 : 6 * n.choose 3 ≤ n ^ 3 := by
      calc 6 * n.choose 3 = Nat.factorial 3 * n.choose 3 := rfl
      _ = n.descFactorial 3 := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
      _ ≤ n ^ 3 := Nat.descFactorial_le_pow n 3
    have h4 : 24 * n.choose 4 ≤ n ^ 4 := by
      calc 24 * n.choose 4 = Nat.factorial 4 * n.choose 4 := rfl
      _ = n.descFactorial 4 := (Nat.descFactorial_eq_factorial_mul_choose n 4).symm
      _ ≤ n ^ 4 := Nat.descFactorial_le_pow n 4
    omega
  have hpoly_le : 24 + 24 * n + 12 * n ^ 2 + 4 * n ^ 3 + n ^ 4 ≤ 48 * n ^ 4 := by
    have hn_z : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn5
    zify; nlinarith
  have hpow4 : n ^ 4 ≤ 2 ^ (12 * s) :=
    (Nat.pow_le_pow_left hn_lt.le 4).trans_eq (by rw [← pow_mul]; ring_nf)
  have hmul : 24 * hammingBallVolume 2 n 4 ≤ 24 * 2 ^ (1 + 12 * s) := by
    calc
      24 * hammingBallVolume 2 n 4 ≤ 48 * n ^ 4 := h24_sum.trans hpoly_le
      _ ≤ 48 * 2 ^ (12 * s) := Nat.mul_le_mul_left 48 hpow4
      _ = 24 * 2 ^ (1 + 12 * s) := by rw [pow_add, pow_one]; ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

/-- Section 9 negative remark (Type 1, all `ℓ ≥ 4`): for `1 ≤ s`, `4 ≤ ℓ`, and
`n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)`, `hammingBallVolume 2 n ℓ ≤ 2 ^ (1 + 4 * (ℓ - 1) * s)`. -/
theorem hammingBallVolume_typeOne_le {s ℓ : ℕ} (hs : 1 ≤ s) (hℓ : 4 ≤ ℓ) :
    hammingBallVolume 2 ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) ℓ ≤ 2 ^ (1 + 4 * (ℓ - 1) * s) := by
  set n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
  have hn_bound : n + 1 ≤ 2 ^ (4 * s) :=
    (typeOne_n_lt hs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hbase : hammingBallVolume 2 n 4 ≤ 2 ^ (1 + 4 * s * (4 - 1)) := by
    simpa [show 4 * s * (4 - 1) = 12 * s by ring] using hammingBallVolume_typeOne_four_le hs
  simpa [show 4 * s * (ℓ - 1) = 4 * (ℓ - 1) * s by ring] using
    hammingBallVolume_two_le_of_base hbase hn_bound (by decide) ℓ hℓ

/-- Section 9 negative remark (Type 2, `ℓ = 3`): for `1 ≤ s` and `n = 2 ^ (2 * s) + 2 ^ s + 1`,
`hammingBallVolume 2 n 3 ≤ 2 ^ (1 + 6 * s)`. -/
theorem hammingBallVolume_typeTwo_three_le {s : ℕ} (hs : 1 ≤ s) :
    hammingBallVolume 2 (2 ^ (2 * s) + 2 ^ s + 1) 3 ≤ 2 ^ (1 + 6 * s) := by
  set u := 2 ^ s
  set n := 2 ^ (2 * s) + 2 ^ s + 1
  have hu2 : 2 ≤ u := two_pow_ge_two hs
  have hn_le : n ≤ 2 * u ^ 2 := by
    have hn_eq : n = u ^ 2 + u + 1 := by
      dsimp only [n, u]; rw [show 2 * s = s * 2 by ring, pow_mul]
    rw [hn_eq]; nlinarith
  have h6_sum : 6 * hammingBallVolume 2 n 3 ≤ 6 + 6 * n + 3 * n ^ 2 + n ^ 3 := by
    rw [hammingBallVolume_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, show 2 - 1 = 1 by decide, one_pow, mul_one]
    have h2 : 2 * n.choose 2 ≤ n ^ 2 := by
      calc 2 * n.choose 2 = Nat.factorial 2 * n.choose 2 := rfl
      _ = n.descFactorial 2 := (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
      _ ≤ n ^ 2 := Nat.descFactorial_le_pow n 2
    have h3 : 6 * n.choose 3 ≤ n ^ 3 := by
      calc 6 * n.choose 3 = Nat.factorial 3 * n.choose 3 := rfl
      _ = n.descFactorial 3 := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
      _ ≤ n ^ 3 := Nat.descFactorial_le_pow n 3
    omega
  have hu6 : u ^ 6 = 2 ^ (6 * s) := by dsimp only [u]; rw [← pow_mul]; congr 1; omega
  have hpoly_le : 6 + 6 * n + 3 * n ^ 2 + n ^ 3 ≤ 12 * u ^ 6 := by
    have hn3 : n ^ 3 ≤ 8 * u ^ 6 :=
      (Nat.pow_le_pow_left hn_le 3).trans_eq (by ring)
    have hn2 : 3 * n ^ 2 ≤ 3 * u ^ 6 := by
      have h4 : 4 ≤ u ^ 2 := by nlinarith
      calc
        3 * n ^ 2 ≤ 3 * (2 * u ^ 2) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hn_le 2)
        _ = 12 * u ^ 4 := by ring
        _ ≤ (3 * u ^ 2) * u ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * u ^ 6 := by ring
    have hn1 : 6 + 6 * n ≤ u ^ 6 := by
      have h4 : 4 ≤ u ^ 2 := by nlinarith
      have h16 : 16 ≤ u ^ 4 := by nlinarith
      calc
        6 + 6 * n ≤ 6 + 6 * (2 * u ^ 2) := Nat.add_le_add_left (Nat.mul_le_mul_left 6 hn_le) 6
        _ ≤ 4 * u ^ 2 + 12 * u ^ 2 := by omega
        _ = 16 * u ^ 2 := by ring
        _ ≤ u ^ 4 * u ^ 2 := Nat.mul_le_mul_right _ h16
        _ = u ^ 6 := by ring
    omega
  have hmul : 6 * hammingBallVolume 2 n 3 ≤ 6 * 2 ^ (1 + 6 * s) := by
    calc
      6 * hammingBallVolume 2 n 3 ≤ 12 * u ^ 6 := h6_sum.trans hpoly_le
      _ = 6 * 2 ^ (1 + 6 * s) := by rw [hu6, pow_add, pow_one]; ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

/-- Section 9 negative remark (Type 2, all `ℓ ≥ 3`): for `1 ≤ s`, `3 ≤ ℓ`, and
`n = 2 ^ (2 * s) + 2 ^ s + 1`, `hammingBallVolume 2 n ℓ ≤ 2 ^ (1 + 3 * (ℓ - 1) * s)`. -/
theorem hammingBallVolume_typeTwo_le {s ℓ : ℕ} (hs : 1 ≤ s) (hℓ : 3 ≤ ℓ) :
    hammingBallVolume 2 (2 ^ (2 * s) + 2 ^ s + 1) ℓ ≤ 2 ^ (1 + 3 * (ℓ - 1) * s) := by
  set u := 2 ^ s
  set n := 2 ^ (2 * s) + 2 ^ s + 1
  have hu2 : 2 ≤ u := two_pow_ge_two hs
  have hn_bound : n + 1 ≤ 2 ^ (3 * s) := by
    have hn_eq : n = u ^ 2 + u + 1 := by
      dsimp only [n, u]; rw [show 2 * s = s * 2 by ring, pow_mul]
    have h3s : u ^ 3 = 2 ^ (3 * s) := by dsimp only [u]; rw [← pow_mul]; congr 1; omega
    rw [hn_eq, ← h3s]; nlinarith
  have hbase : hammingBallVolume 2 n 3 ≤ 2 ^ (1 + 3 * s * (3 - 1)) := by
    simpa [show 3 * s * (3 - 1) = 6 * s by ring] using hammingBallVolume_typeTwo_three_le hs
  simpa [show 3 * s * (ℓ - 1) = 3 * (ℓ - 1) * s by ring] using
    hammingBallVolume_two_le_of_base hbase hn_bound (by decide) ℓ hℓ

/-- Section 9 sphere-packing failure for Type 1 BCH codes `C_{(2, n, 2 * ℓ, 0)}` (`n =
(2 ^ (2 * s) + 1) * (2 ^ s - 1)`, `1 ≤ s`, `4 ≤ ℓ`) when `2 * ℓ - 3 ≤ 2 ^ (2 * s) / (2 ^ s + 1)`:
`finrank C = n - 1 - 4 * (ℓ - 1) * s`, so `2 ^ (n - finrank C) < hammingBallVolume 2 n ℓ` fails. -/
theorem not_spherePacking_typeOne_bchCode {s ℓ : ℕ} (hs : 1 ≤ s) (hℓ : 4 ≤ ℓ)
    (hcoset : 2 * ℓ - 3 ≤ 2 ^ (2 * s) / (2 ^ s + 1))
    {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(Nat.mul_pos (Nat.succ_pos _) (mersenne_n_pos hs)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β (2 * ℓ) 0
    Module.finrank (ZMod 2) C = n - 1 - 4 * (ℓ - 1) * s ∧
      ¬ (Fintype.card (ZMod 2) ^ (Fintype.card (Fin n) - Module.finrank (ZMod 2) C) <
        hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin n)) ℓ) := by
  dsimp only
  set n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
  set lam := 2 ^ s + 1
  have hprod : 2 ^ (4 * s) - 1 = lam * n := by
    dsimp only [lam, n]
    zify [Nat.one_le_pow s 2 (by decide), Nat.one_le_pow (4 * s) 2 (by decide)]
    rw [show 4 * s = s * 4 by ring, show 2 * s = s * 2 by ring, pow_mul, pow_mul]; ring
  have hdvd : lam ∣ 2 ^ (4 * s) - 1 := ⟨n, hprod⟩
  have hlam1 : 1 ≤ lam := Nat.le_add_left 1 _
  have hn_eq : (2 ^ (4 * s) - 1) / lam = n := by rw [hprod, Nat.mul_div_cancel_left n hlam1]
  have hlam_lt : lam < 2 ^ (4 * s / 2) := by
    rw [show 4 * s / 2 = 2 * s by omega]
    have h2s : 2 ≤ 2 ^ s := two_pow_ge_two hs
    have hmul : 2 ^ s * 2 ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_left _ h2s
    rw [show 2 * s = s + s by omega, pow_add]; omega
  have : NeZero n := ⟨(Nat.mul_pos (Nat.succ_pos _) (mersenne_n_pos hs)).ne'⟩
  have hcop : Nat.Coprime 2 n := by rw [← hn_eq]; exact secfinal_n_odd (by omega : 1 ≤ 4 * s) hdvd
  have hlem := lem_secfinal (s := 4 * s) (lam := lam) (by omega) hlam1 hdvd hlam_lt
  rw [hn_eq, show (4 * s + 1) / 2 = 2 * s by omega] at hlem
  obtain ⟨hdim, hle_n⟩ := finrank_bchCode_zero_even_of_coset_bound hcop (by omega : 2 ≤ ℓ)
    (fun i hi1 hi_le hi_odd ↦ hlem.2 i hi1 (hi_le.trans hcoset) hi_odd) hβ
  rw [show (ℓ - 1) * (4 * s) = 4 * (ℓ - 1) * s by ring] at hdim hle_n
  refine ⟨hdim, ?_⟩
  rw [ZMod.card 2, Fintype.card_fin, hdim, Nat.sub_sub, Nat.sub_sub_self hle_n]
  exact not_lt_of_ge (hammingBallVolume_typeOne_le hs hℓ)

/-- Section 9 sphere-packing failure for Type 2 BCH codes `C_{(2, n, 2 * ℓ, 0)}`
(`n = 2 ^ (2 * s) + 2 ^ s + 1`, `1 ≤ s`, `3 ≤ ℓ`) when
`2 * ℓ - 3 ≤ 2 ^ ((3 * s + 1) / 2) / (2 ^ s - 1)`: `finrank C = n - 1 - 3 * (ℓ - 1) * s`, so
`2 ^ (n - finrank C) < hammingBallVolume 2 n ℓ` fails. -/
theorem not_spherePacking_typeTwo_bchCode {s ℓ : ℕ} (hs : 1 ≤ s) (hℓ : 3 ≤ ℓ)
    (hcoset : 2 * ℓ - 3 ≤ 2 ^ ((3 * s + 1) / 2) / (2 ^ s - 1))
    {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ (2 * s) + 2 ^ s + 1)) :
    let n := 2 ^ (2 * s) + 2 ^ s + 1
    let C := Coding.bchCode (ZMod 2) n β (2 * ℓ) 0
    Module.finrank (ZMod 2) C = n - 1 - 3 * (ℓ - 1) * s ∧
      ¬ (Fintype.card (ZMod 2) ^ (Fintype.card (Fin n) - Module.finrank (ZMod 2) C) <
        hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin n)) ℓ) := by
  dsimp only
  set n := 2 ^ (2 * s) + 2 ^ s + 1
  set lam := 2 ^ s - 1
  have hprod : 2 ^ (3 * s) - 1 = lam * n := by
    dsimp only [lam, n]
    zify [Nat.one_le_pow s 2 (by decide), Nat.one_le_pow (3 * s) 2 (by decide)]
    rw [show 3 * s = s * 3 by ring, show 2 * s = s * 2 by ring, pow_mul, pow_mul]; ring
  have hdvd : lam ∣ 2 ^ (3 * s) - 1 := ⟨n, hprod⟩
  have hlam1 : 1 ≤ lam := by have : 2 ≤ 2 ^ s := two_pow_ge_two hs; omega
  have hn_eq : (2 ^ (3 * s) - 1) / lam = n := by rw [hprod, Nat.mul_div_cancel_left n hlam1]
  have hlam_lt : lam < 2 ^ (3 * s / 2) := by
    have hle : 2 ^ s ≤ 2 ^ (3 * s / 2) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [lam]; omega
  have hcop : Nat.Coprime 2 n := by rw [← hn_eq]; exact secfinal_n_odd (by omega : 1 ≤ 3 * s) hdvd
  have hlem := lem_secfinal (s := 3 * s) (lam := lam) (by omega) hlam1 hdvd hlam_lt
  rw [hn_eq] at hlem
  obtain ⟨hdim, hle_n⟩ := finrank_bchCode_zero_even_of_coset_bound hcop (by omega : 2 ≤ ℓ)
    (fun i hi1 hi_le hi_odd ↦ hlem.2 i hi1 (hi_le.trans hcoset) hi_odd) hβ
  rw [show (ℓ - 1) * (3 * s) = 3 * (ℓ - 1) * s by ring] at hdim hle_n
  refine ⟨hdim, ?_⟩
  rw [ZMod.card 2, Fintype.card_fin, hdim, Nat.sub_sub, Nat.sub_sub_self hle_n]
  exact not_lt_of_ge (hammingBallVolume_typeTwo_le hs hℓ)

end Section9NegativeRemarks

end Papers.arxiv_2510_22259
