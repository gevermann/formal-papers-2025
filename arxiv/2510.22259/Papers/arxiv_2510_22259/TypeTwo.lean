module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2510_22259.BchEquiv

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_22259.SemiprimitiveWeights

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
# Section 5: The Second Type of Binary BCH Codes and Their Extended Codes

This module formalizes Section 5 of `arXiv:2510.22259v1` under standard
Lean axioms, treating binary BCH codes `C_{(2, n, 3, 1)}` of length `n = 2^{2s} + 2^s + 1`
(`s ≥ 2`) and their distance-optimal parity extensions:

- Length arithmetic and primitive roots of unity:
  `typeTwo_n_dvd`, `typeTwo_n_odd`, `orderOf_two_typeTwo`, `isPrimitiveRoot_typeTwo_of_primitive`,
  `exists_isPrimitiveRoot_typeTwo_galoisField`.
- Lemma 5.1 (`lem_sec4`): for `s ≥ 3`, `ord_n(2) = 3s`, and `i ∈ {1, 3}` are coset leaders with
  coset size `3s`.
- Theorem 5.2 (`thm_two1`): for `s ≥ 2`, `C_{(2, n, 3, 1)}` has parameters
  `[n, n - 3s, 3 ≤ d ≤ 4]`, and its parity extension `overline{C_{(2, n, 3, 1)}}` has parameters
  `[n + 1, n - 3s, 4]` and is distance-optimal with respect to the sphere-packing bound.
- Conjecture 5.3 (`ConjTypeTwoThreeOne`, `d(C_{(2, n, 3, 1)}) = 3` for all `s ≥ 2`) and Remark 5.4
  (`rem_typeTwo_three_one`) confirming the `Even s` case via `thm_lld`.
- Examples 5.5–5.6 (`example_typeTwo_s2`, `example_typeTwo_s2_galoisField`, `example_typeTwo_s3`,
  `example_typeTwo_s3_galoisField`) for `s = 2` (`[21, 15, 3]` / `[22, 15, 4]`) and `s = 3`
  (`[73, 64, 3]` / `[74, 64, 4]`).
-/

public section

namespace Papers.arxiv_2510_22259

open Finset Polynomial TauCeti

/-! ### 1. Length arithmetic and primitive roots for `n = 2^{2s} + 2^s + 1` -/

section TypeTwoArithmetic

/-- Divisibility `2^{2s} + 2^s + 1 ∣ 2^{3s} - 1`. -/
theorem typeTwo_n_dvd (s : ℕ) : 2 ^ (2 * s) + 2 ^ s + 1 ∣ 2 ^ (3 * s) - 1 := by
  refine ⟨2 ^ s - 1, ?_⟩
  zify [Nat.one_le_pow s 2 (by decide), Nat.one_le_pow (3 * s) 2 (by decide)]
  rw [show 3 * s = s * 3 by ring, show 2 * s = s * 2 by ring, pow_mul, pow_mul]
  ring

/-- Oddness (`Coprime 2 n`) for `n = 2^{2s} + 2^s + 1`. -/
theorem typeTwo_n_odd (s : ℕ) : Nat.Coprime 2 (2 ^ (2 * s) + 2 ^ s + 1) := by
  rw [Nat.coprime_two_left]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · decide
  · obtain ⟨a, ha⟩ := dvd_pow_self 2 (show 2 * s ≠ 0 by omega)
    obtain ⟨b, hb⟩ := dvd_pow_self 2 (show s ≠ 0 by omega)
    exact ⟨a + b, by omega⟩

/-- Multiplicative order of `2` modulo `2^{2s} + 2^s + 1` is `3s` for `s ≥ 1`. -/
theorem orderOf_two_typeTwo {s : ℕ} (hs : 1 ≤ s) :
    orderOf (2 : ZMod (2 ^ (2 * s) + 2 ^ s + 1)) = 3 * s := by
  set n := 2 ^ (2 * s) + 2 ^ s + 1
  have hn_pos : 0 < n := by positivity
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (2 : ZMod n) ^ (3 * s) = 1 := by
    rw [← sub_eq_zero,
      show (2 : ZMod n) ^ (3 * s) - 1 = ((2 ^ (3 * s) - 1 : ℕ) : ZMod n) by
        rw [Nat.cast_sub (Nat.one_le_pow (3 * s) 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one],
      ZMod.natCast_eq_zero_iff]
    exact typeTwo_n_dvd s
  have hdvd : orderOf (2 : ZMod n) ∣ 3 * s := orderOf_dvd_of_pow_eq_one hpow
  by_contra hne
  have hlt : orderOf (2 : ZMod n) < 3 * s := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
  have hle : orderOf (2 : ZMod n) ≤ 2 * s := by
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
      · omega
      · omega
      · exact hk2
    have hmul := Nat.mul_le_mul_left (orderOf (2 : ZMod n)) hk2
    omega
  have hord_pos : 0 < orderOf (2 : ZMod n) := by
    rw [show (2 : ZMod n) = ((ZMod.unitOfCoprime 2 (typeTwo_n_odd s) : (ZMod n)ˣ) : ZMod n)
      from rfl, orderOf_units]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  have hndvd : n ∣ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff,
      show ((2 ^ orderOf (2 : ZMod n) - 1 : ℕ) : ZMod n) =
          (2 : ZMod n) ^ orderOf (2 : ZMod n) - 1 by
        rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one],
      pow_orderOf_eq_one, sub_self]
  have hpow_pos : 0 < 2 ^ orderOf (2 : ZMod n) - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hord_pos.ne' (by decide))
  have hle_n : n ≤ 2 ^ orderOf (2 : ZMod n) - 1 := Nat.le_of_dvd hpow_pos hndvd
  have hpow_le : 2 ^ orderOf (2 : ZMod n) ≤ 2 ^ (2 * s) :=
    Nat.pow_le_pow_right (by decide) hle
  have hn_gt : 2 ^ (2 * s) < n := by
    have h2s : 0 < 2 ^ s := by positivity
    dsimp only [n]
    omega
  omega

/-- If `α` is a primitive `(2^{3s} - 1)`-th root of unity (e.g. a primitive element of
`GF(2^{3s})`) for `s ≥ 1`, then `β = α^(2^s - 1)` is a primitive `(2^{2s} + 2^s + 1)`-th root of
unity. -/
theorem isPrimitiveRoot_typeTwo_of_primitive {K : Type*} [CommMonoid K] {s : ℕ} (hs : 1 ≤ s)
    {α : K} (hα : IsPrimitiveRoot α (2 ^ (3 * s) - 1)) :
    IsPrimitiveRoot (α ^ (2 ^ s - 1)) (2 ^ (2 * s) + 2 ^ s + 1) := by
  have hpos : 0 < 2 ^ (3 * s) - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
  have hprod : 2 ^ (3 * s) - 1 = (2 ^ s - 1) * (2 ^ (2 * s) + 2 ^ s + 1) := by
    zify [Nat.one_le_pow s 2 (by decide), Nat.one_le_pow (3 * s) 2 (by decide)]
    rw [show 3 * s = s * 3 by ring, show 2 * s = s * 2 by ring, pow_mul, pow_mul]
    ring
  exact hα.pow hpos hprod

/-- Existence of a primitive `(2^{2s} + 2^s + 1)`-th root of unity in `GaloisField 2 (3 * s)` for
`s ≥ 1`. -/
theorem exists_isPrimitiveRoot_typeTwo_galoisField {s : ℕ} (hs : 1 ≤ s) :
    ∃ β : GaloisField 2 (3 * s), IsPrimitiveRoot β (2 ^ (2 * s) + 2 ^ s + 1) := by
  classical
  have : Fintype (GaloisField 2 (3 * s)) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 (3 * s))ˣ)
  have hcard : Fintype.card (GaloisField 2 (3 * s)) = 2 ^ (3 * s) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (3 * s) (by omega)
  have hord : orderOf (u : GaloisField 2 (3 * s)) = 2 ^ (3 * s) - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  have hα : IsPrimitiveRoot (u : GaloisField 2 (3 * s)) (2 ^ (3 * s) - 1) :=
    IsPrimitiveRoot.iff_orderOf.mpr hord
  exact ⟨(u : GaloisField 2 (3 * s)) ^ (2 ^ s - 1), isPrimitiveRoot_typeTwo_of_primitive hs hα⟩

end TypeTwoArithmetic

/-! ### 2. Coset structure and parameters of `C_{(2, n, 3, 1)}` and `overline{C_{(2, n, 3, 1)}}` -/

section TypeTwoMain

/-- **Lemma 5.1 (`lem-sec4`)**: for `s ≥ 3` and `n = 2^{2s} + 2^s + 1`, the multiplicative order
of `2` modulo `n` is `3s`, and every `i ∈ {1, 3}` is a coset leader of its `2`-cyclotomic coset
modulo `n` with cardinality `3s`. -/
theorem lem_sec4 {s : ℕ} (hs : 3 ≤ s) :
    let n := 2 ^ (2 * s) + 2 ^ s + 1
    orderOf (2 : ZMod n) = 3 * s ∧
      ∀ i ∈ ({1, 3} : Finset ℕ),
        (i < n ∧ ZMod.IsCosetLeader n 2 (i : ZMod n)) ∧
          #(ZMod.cyclotomicCoset n 2 (i : ZMod n)) = 3 * s := by
  dsimp only
  set n := 2 ^ (2 * s) + 2 ^ s + 1
  have hord : orderOf (2 : ZMod n) = 3 * s := orderOf_two_typeTwo (by omega)
  have hn_pos : 0 < n := by positivity
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hcop : Nat.Coprime 2 n := typeTwo_n_odd s
  have hm2 : 2 ≤ orderOf (2 : ZMod n) := by rw [hord]; omega
  have hn_lo : 2 ^ (orderOf (2 : ZMod n) / 2) < n := by
    rw [hord]
    have hle_exp : 3 * s / 2 ≤ 2 * s := by omega
    have hpow_le : 2 ^ (3 * s / 2) ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) hle_exp
    have h2s : 0 < 2 ^ s := by positivity
    dsimp only [n]
    omega
  have hn_hi : n ≤ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [hord]
    have hpos : 0 < 2 ^ (3 * s) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
    exact Nat.le_of_dvd hpos (typeTwo_n_dvd s)
  refine ⟨hord, fun i hi ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  have hi1 : 1 ≤ i := by rcases hi with rfl | rfl <;> omega
  have hi3 : i ≤ 3 := by rcases hi with rfl | rfl <;> omega
  have hnot2 : ¬ 2 ∣ i := by rcases hi with rfl | rfl <;> decide
  have hi_bound :
      i ≤ n * 2 ^ ((orderOf (2 : ZMod n) + 1) / 2) / (2 ^ orderOf (2 : ZMod n) - 1) := by
    rw [hord]
    have hqm_pos : 0 < 2 ^ (3 * s) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
    refine le_trans hi3 ((Nat.le_div_iff_mul_le hqm_pos).mpr ?_)
    have hfact : 2 ^ (3 * s) - 1 = n * (2 ^ s - 1) := by
      dsimp only [n]
      zify [Nat.one_le_pow s 2 (by decide), Nat.one_le_pow (3 * s) 2 (by decide)]
      rw [show 3 * s = s * 3 by ring, show 2 * s = s * 2 by ring, pow_mul, pow_mul]
      ring
    have hexp : s + 2 ≤ (3 * s + 1) / 2 := by omega
    have hpow : 4 * 2 ^ s ≤ 2 ^ ((3 * s + 1) / 2) := by
      calc
        4 * 2 ^ s = 2 ^ (s + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ ((3 * s + 1) / 2) := Nat.pow_le_pow_right (by decide) hexp
    have h3 : 3 * (2 ^ s - 1) ≤ 2 ^ ((3 * s + 1) / 2) := by omega
    calc
      3 * (2 ^ (3 * s) - 1) = n * (3 * (2 ^ s - 1)) := by rw [hfact]; ring
      _ ≤ n * 2 ^ ((3 * s + 1) / 2) := Nat.mul_le_mul_left n h3
  obtain ⟨hcard, hlead⟩ :=
    lem_aks_of_two_le_orderOf hcop (by decide) hm2 hn_lo hn_hi hi1 hi_bound
  exact ⟨hlead hnot2, hord ▸ hcard⟩

private lemma three_mul_lt_typeTwo_n {s : ℕ} (hs : 2 ≤ s) :
    3 * s < 2 ^ (2 * s) + 2 ^ s + 1 := by
  have hle : 3 * s ≤ 2 ^ (2 * s) := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk1 : 3 * (k + 1) ≤ 4 * (3 * k) := by omega
      have hpow : 4 * 2 ^ (2 * k) = 2 ^ (2 * (k + 1)) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        ring
      linarith [Nat.mul_le_mul_left 4 ih]
  have h2s : 0 < 2 ^ s := by positivity
  omega

private lemma two_pow_lt_hammingBallVolume_typeTwo (s : ℕ) :
    2 ^ (3 * s) < hammingBallVolume 2 (2 ^ (2 * s) + 2 ^ s + 1) 2 := by
  set n := 2 ^ (2 * s) + 2 ^ s + 1
  rw [hammingBallVolume_two_two]
  obtain ⟨m, hm⟩ := Nat.coprime_two_left.mp (typeTwo_n_odd s)
  have hdiv : n * (n - 1) / 2 = n * m := by
    rw [show n - 1 = 2 * m by omega, ← mul_assoc, mul_comm n 2, mul_assoc,
      Nat.mul_div_right _ (by decide)]
  rw [hdiv]
  have hz : (2 : ℤ) * ((2 ^ (3 * s) : ℕ) : ℤ) <
      (2 : ℤ) * ((1 + n + n * m : ℕ) : ℤ) := by
    set u : ℤ := (2 : ℤ) ^ s
    have h2m : (2 : ℤ) * m = u ^ 2 + u := by
      have hm' : ((2 * m : ℕ) : ℤ) = ((2 ^ (2 * s) + 2 ^ s : ℕ) : ℤ) := by
        exact_mod_cast (show 2 * m = 2 ^ (2 * s) + 2 ^ s by omega)
      push_cast at hm'
      rw [show 2 * s = s * 2 by ring, pow_mul] at hm'
      exact hm'
    have hn_z : (n : ℤ) = u ^ 2 + u + 1 := by
      dsimp only [n, u]
      push_cast
      rw [show 2 * s = s * 2 by ring, pow_mul]
    have hu3 : (2 : ℤ) ^ (3 * s) = u ^ 3 := by
      dsimp only [u]
      rw [show 3 * s = s * 3 by ring, pow_mul]
    have hdiff : (2 : ℤ) * (1 + (n : ℤ) + (n : ℤ) * m) - 2 * (2 : ℤ) ^ (3 * s) =
        (u ^ 2 - u + 4) * (u ^ 2 + u + 1) := by
      have hmul : (2 : ℤ) * ((n : ℤ) * m) = (n : ℤ) * ((2 : ℤ) * m) := by ring
      rw [mul_add, mul_add, hmul, h2m, hn_z, hu3]
      ring
    have h1 : 0 < u ^ 2 - u + 4 := by
      nlinarith [sq_nonneg (2 * u - 1)]
    have h2 : 0 < u ^ 2 + u + 1 := by
      have hu0 : 0 ≤ u := by positivity
      nlinarith
    have hpos : 0 < (u ^ 2 - u + 4) * (u ^ 2 + u + 1) := mul_pos h1 h2
    push_cast
    linarith
  exact_mod_cast (by linarith : ((2 ^ (3 * s) : ℕ) : ℤ) < ((1 + n + n * m : ℕ) : ℤ))

private lemma two_pow_succ_lt_hammingBallVolume_typeTwo_succ {s : ℕ} (hs : 2 ≤ s) :
    2 ^ (3 * s + 1) < hammingBallVolume 2 (2 ^ (2 * s) + 2 ^ s + 2) 2 := by
  set n := 2 ^ (2 * s) + 2 ^ s + 1
  rw [show 2 ^ (2 * s) + 2 ^ s + 2 = n + 1 by omega, hammingBallVolume_two_two]
  obtain ⟨m, hm⟩ := Nat.coprime_two_left.mp (typeTwo_n_odd s)
  have hdiv : (n + 1) * (n + 1 - 1) / 2 = (m + 1) * n := by
    rw [Nat.add_sub_cancel, show n + 1 = 2 * (m + 1) by omega, mul_assoc,
      Nat.mul_div_right _ (by decide)]
  rw [hdiv]
  have hz : (2 : ℤ) * ((2 ^ (3 * s + 1) : ℕ) : ℤ) <
      (2 : ℤ) * ((1 + (n + 1) + (m + 1) * n : ℕ) : ℤ) := by
    set u : ℤ := (2 : ℤ) ^ s
    have hu4 : 4 ≤ u := by
      have : 4 ≤ 2 ^ s := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs)
      dsimp only [u]
      exact_mod_cast this
    have h2m : (2 : ℤ) * (m + 1) = u ^ 2 + u + 2 := by
      have hm' : ((2 * m : ℕ) : ℤ) = ((2 ^ (2 * s) + 2 ^ s : ℕ) : ℤ) := by
        exact_mod_cast (show 2 * m = 2 ^ (2 * s) + 2 ^ s by omega)
      push_cast at hm'
      rw [show 2 * s = s * 2 by ring, pow_mul] at hm'
      linarith
    have hn_z : (n : ℤ) = u ^ 2 + u + 1 := by
      dsimp only [n, u]
      push_cast
      rw [show 2 * s = s * 2 by ring, pow_mul]
    have hu3 : (2 : ℤ) ^ (3 * s + 1) = 2 * u ^ 3 := by
      dsimp only [u]
      rw [pow_succ', show 3 * s = s * 3 by ring, pow_mul]
    have hdiff : (2 : ℤ) * (1 + ((n : ℤ) + 1) + ((m : ℤ) + 1) * n) -
        2 * (2 : ℤ) ^ (3 * s + 1) = (u ^ 2 - 3 * u + 8) * (u ^ 2 + u + 1) := by
      have hmul : (2 : ℤ) * (((m : ℤ) + 1) * n) = (2 * (m + 1)) * n := by ring
      rw [mul_add, mul_add, hmul, h2m, hn_z, hu3]
      ring
    have h1 : 0 < u ^ 2 - 3 * u + 8 := by nlinarith
    have h2 : 0 < u ^ 2 + u + 1 := by nlinarith
    have hpos : 0 < (u ^ 2 - 3 * u + 8) * (u ^ 2 + u + 1) := mul_pos h1 h2
    push_cast
    linarith
  exact_mod_cast (by linarith : ((2 ^ (3 * s + 1) : ℕ) : ℤ) < ((1 + (n + 1) + (m + 1) * n : ℕ) : ℤ))

/-- **Theorem 5.2 (`thm-two1`)**: for `s ≥ 2`, `n = 2^{2s} + 2^s + 1`, and a primitive `n`-th
root of unity `β` in a field extension `K` of `ZMod 2`, `C = C_{(2, n, 3, 1)}` has parameters
`[n, n - 3s, 3 ≤ d ≤ 4]`, while `parityExtension C` has parameters `[n + 1, n - 3s, 4]` and is
distance-optimal with respect to the sphere-packing bound. -/
theorem thm_two1 {s : ℕ} (hs : 2 ≤ s) {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ (2 * s) + 2 ^ s + 1)) :
    let n := 2 ^ (2 * s) + 2 ^ s + 1
    let C := Coding.bchCode (ZMod 2) n β 3 1
    let Cbar := parityExtension C
    Module.finrank (ZMod 2) C = n - 3 * s ∧
      3 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ 4 ∧
      Module.finrank (ZMod 2) Cbar = n - 3 * s ∧
      (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist = 4 ∧
      IsDistanceOptimal Cbar := by
  dsimp only
  set n := 2 ^ (2 * s) + 2 ^ s + 1
  set C := Coding.bchCode (ZMod 2) n β 3 1
  set Cbar := parityExtension C
  have hn_pos : 0 < n := by positivity
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hs1 : 1 ≤ s := by omega
  have hord : orderOf (2 : ZMod n) = 3 * s := orderOf_two_typeTwo hs1
  have hdim : Module.finrank (ZMod 2) C = n - 3 * s := by
    have hfr := finrank_bchCode_of_coset_reps (F := ZMod 2) (K := K) hβ (δ := 3) (b := 1)
      (T := {(1 : ZMod n)})
      (fun j hj ↦ by
        refine ⟨1, Finset.mem_singleton_self _, ZMod.mem_cyclotomicCoset.mpr ?_⟩
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩)
      (fun γ hγ ↦ by
        rw [Finset.mem_singleton.mp hγ]
        exact ⟨0, by decide, by simpa using ZMod.self_mem_cyclotomicCoset n 2 (1 : ZMod n)⟩)
      (by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _)
    rw [Finset.sum_singleton, ZMod.card 2, ZMod.card_cyclotomicCoset_one (typeTwo_n_odd s),
      Nat.cast_ofNat, hord] at hfr
    exact hfr
  have h3s_lt : 3 * s < n := three_mul_lt_typeTwo_n hs
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank (ZMod 2) C = 0 := by rw [hbot, finrank_bot]
    omega
  have hd3 : 3 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist :=
    Coding.bch_le_hammingMinDist_bchCode (ZMod 2) hβ hC_ne
  have hsp : Fintype.card (ZMod 2) ^ (Fintype.card (Fin n) - Module.finrank (ZMod 2) C) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin n)) 2 := by
    rw [ZMod.card 2, Fintype.card_fin, hdim, show n - (n - 3 * s) = 3 * s by omega]
    exact two_pow_lt_hammingBallVolume_typeTwo s
  have hd4_le : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ 4 :=
    hammingMinDist_le_two_mul_of_lt_hammingBallVolume C 2 hsp
  have hdim_bar : Module.finrank (ZMod 2) Cbar = n - 3 * s := by
    dsimp only [Cbar]
    rw [finrank_parityExtension, hdim]
  have hd4_bar_ge : 4 ≤ (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist :=
    two_mul_le_hammingMinDist_parityExtension hC_ne (t := 2) (by omega) hd3
  have hsp_bar :
      Fintype.card (ZMod 2) ^ (Fintype.card (Option (Fin n)) - Module.finrank (ZMod 2) Cbar) <
        hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Option (Fin n))) 2 := by
    rw [ZMod.card 2, Fintype.card_option, Fintype.card_fin, hdim_bar,
      show n + 1 - (n - 3 * s) = 3 * s + 1 by omega,
      show n + 1 = 2 ^ (2 * s) + 2 ^ s + 2 by dsimp only [n]]
    exact two_pow_succ_lt_hammingBallVolume_typeTwo_succ hs
  obtain ⟨hd4_bar, hopt_bar⟩ := isDistanceOptimal_of_sphere_packing_bound Cbar 2 hd4_bar_ge hsp_bar
  exact ⟨hdim, hd3, hd4_le, hdim_bar, hd4_bar, hopt_bar⟩

end TypeTwoMain

/-! ### 3. Open conjecture `d(C_{(2, n, 3, 1)}) = 3` and the even-`s` remark -/

section TypeTwoConjecture

/-- **Conjecture 5.3**: for every integer `s ≥ 2`, the Type 2 binary BCH code
`C_{(2, 2^{2s} + 2^s + 1, 3, 1)}` has minimum Hamming distance `3`. -/
def ConjTypeTwoThreeOne : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K],
    Fintype.card K = 2 ^ (3 * s) → ∀ {β : K},
      IsPrimitiveRoot β (2 ^ (2 * s) + 2 ^ s + 1) →
      (Coding.bchCode (ZMod 2) (2 ^ (2 * s) + 2 ^ s + 1) β 3 1 :
        Set (Fin (2 ^ (2 * s) + 2 ^ s + 1) → ZMod 2)).hammingMinDist = 3

/-- Definitional expansion of `ConjTypeTwoThreeOne`. -/
theorem conjTypeTwoThreeOne_def :
    ConjTypeTwoThreeOne =
      (∀ s : ℕ, 2 ≤ s → ∀ {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K],
        Fintype.card K = 2 ^ (3 * s) → ∀ {β : K},
          IsPrimitiveRoot β (2 ^ (2 * s) + 2 ^ s + 1) →
          (Coding.bchCode (ZMod 2) (2 ^ (2 * s) + 2 ^ s + 1) β 3 1 :
            Set (Fin (2 ^ (2 * s) + 2 ^ s + 1) → ZMod 2)).hammingMinDist = 3) := by
  rfl

/-- Equivalence characterization of `ConjTypeTwoThreeOne`. -/
theorem conjTypeTwoThreeOne_iff :
    ConjTypeTwoThreeOne ↔
      ∀ s : ℕ, 2 ≤ s → ∀ {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K],
        Fintype.card K = 2 ^ (3 * s) → ∀ {β : K},
          IsPrimitiveRoot β (2 ^ (2 * s) + 2 ^ s + 1) →
          (Coding.bchCode (ZMod 2) (2 ^ (2 * s) + 2 ^ s + 1) β 3 1 :
            Set (Fin (2 ^ (2 * s) + 2 ^ s + 1) → ZMod 2)).hammingMinDist = 3 := by
  rw [conjTypeTwoThreeOne_def]

/-- **Remark 5.4**: when `s` is even, `3 ∣ 2^{2s} + 2^s + 1` and consequently `C_{(2, n, 3, 1)}`
has minimum Hamming distance `3` by the Li–Li–Ding exact-distance criterion (`thm_lld`). -/
theorem rem_typeTwo_three_one {s : ℕ} (heven : Even s)
    {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β (2 ^ (2 * s) + 2 ^ s + 1)) :
    let n := 2 ^ (2 * s) + 2 ^ s + 1
    3 ∣ n ∧ (Coding.bchCode (ZMod 2) n β 3 1 : Set (Fin n → ZMod 2)).hammingMinDist = 3 := by
  dsimp only
  set n := 2 ^ (2 * s) + 2 ^ s + 1
  have hn_pos : 0 < n := by positivity
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hdvd_n : 3 ∣ n := by
    rw [← ZMod.natCast_eq_zero_iff]
    obtain ⟨k, rfl⟩ := heven
    have h2sq : (2 : ZMod 3) ^ 2 = 1 := by decide
    dsimp only [n]
    push_cast
    rw [show k + k = 2 * k by omega, pow_mul (2 : ZMod 3) 2 (2 * k),
      pow_mul (2 : ZMod 3) 2 k, h2sq, one_pow, one_pow]
    decide
  have hdvd_b : (3 : ℤ) ∣ (1 : ℤ) - 1 := ⟨0, by ring⟩
  exact ⟨hdvd_n, thm_lld (F := ZMod 2) hβ (by decide : 1 ≤ 3) hdvd_n hdvd_b⟩

end TypeTwoConjecture

/-! ### 4. Concrete examples (`s = 2` and `s = 3`) -/

section TypeTwoExamples

/-- **Example 5.5 (`s = 2`, `n = 21`)**: `C_{(2, 21, 3, 1)}` has parameters `[21, 15, 3]` and its
parity extension has parameters `[22, 15, 4]` and is distance-optimal. -/
theorem example_typeTwo_s2 {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β 21) :
    let C := Coding.bchCode (ZMod 2) 21 β 3 1
    let Cbar := parityExtension C
    Module.finrank (ZMod 2) C = 15 ∧
      (C : Set (Fin 21 → ZMod 2)).hammingMinDist = 3 ∧
      Module.finrank (ZMod 2) Cbar = 15 ∧
      (Cbar : Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 4 ∧
      IsDistanceOptimal Cbar := by
  dsimp only
  have hmain := thm_two1 (s := 2) (by decide) hβ
  have hd3 : (Coding.bchCode (ZMod 2) 21 β 3 1 : Set (Fin 21 → ZMod 2)).hammingMinDist = 3 :=
    (rem_typeTwo_three_one (s := 2) (by decide) hβ).2
  have hd4 :
      (parityExtension (Coding.bchCode (ZMod 2) 21 β 3 1) :
        Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 4 := by
    have hodd :
        Odd (Coding.bchCode (ZMod 2) 21 β 3 1 : Set (Fin 21 → ZMod 2)).hammingMinDist := by
      rw [hd3]
      decide
    rw [hammingMinDist_parityExtension_eq_add_one_of_odd hodd, hd3]
  exact ⟨hmain.1, hd3, hmain.2.2.2.1, hd4, hmain.2.2.2.2.2⟩

/-- Concrete `GaloisField 2 6` witness for Example 5.5 (`s = 2`, `[21, 15, 3]` and
`[22, 15, 4]`). -/
theorem example_typeTwo_s2_galoisField :
    ∃ β : GaloisField 2 6, IsPrimitiveRoot β 21 ∧
      let C := Coding.bchCode (ZMod 2) 21 β 3 1
      let Cbar := parityExtension C
      Module.finrank (ZMod 2) C = 15 ∧
        (C : Set (Fin 21 → ZMod 2)).hammingMinDist = 3 ∧
        Module.finrank (ZMod 2) Cbar = 15 ∧
        (Cbar : Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 4 ∧
        IsDistanceOptimal Cbar := by
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeTwo_galoisField (s := 2) (by decide)
  exact ⟨β, hβ, example_typeTwo_s2 hβ⟩

/-- **Example 5.6 (`s = 3`, `n = 73`)**: `C_{(2, 73, 3, 1)}` has parameters `[73, 64, 3]` and its
parity extension has parameters `[74, 64, 4]` and is distance-optimal. -/
theorem example_typeTwo_s3 {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {β : K} (hβ : IsPrimitiveRoot β 73) :
    let C := Coding.bchCode (ZMod 2) 73 β 3 1
    let Cbar := parityExtension C
    Module.finrank (ZMod 2) C = 64 ∧
      (C : Set (Fin 73 → ZMod 2)).hammingMinDist = 3 ∧
      Module.finrank (ZMod 2) Cbar = 64 ∧
      (Cbar : Set (Option (Fin 73) → ZMod 2)).hammingMinDist = 4 ∧
      IsDistanceOptimal Cbar := by
  dsimp only
  have hmain := thm_two1 (s := 3) (by decide) hβ
  have hdvd_n : binPolyMul 665 24884350660641091033 = 2 ^ 73 + 1 := by
    rw [← binMulFuel_eq 10 665 24884350660641091033 (by decide)]
    decide
  have hbez : ∀ r : ℕ, r.Prime → r ∣ 73 →
      ∃ u v : ℕ, binPolyMul u 665 ^^^ binPolyMul v (2 ^ (73 / r) + 1) = 1 := by
    intro r hr_prime hr_dvd
    have hr73 : r = 73 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 73)).mp hr_dvd).resolve_left hr_prime.ne_one
    subst hr73
    refine ⟨1, 392, ?_⟩
    rw [← binMulFuel_eq 1 1 665 (by decide),
      ← binMulFuel_eq 9 392 (2 ^ (73 / 73) + 1) (by decide)]
    decide
  obtain ⟨β₀, hβ₀_prim, hβ₀_root⟩ :=
    exists_isPrimitiveRoot_of_fromBinPoly_dvd hβ (by decide : 2 ≤ 665) hdvd_n hbez
  have hgen : Coding.bchGenPoly (ZMod 2) 73 β₀ 3 1 = minpoly (ZMod 2) β₀ :=
    bchGenPoly_three_one_eq_minpoly (by decide) hβ₀_prim
  have hmin_dvd : minpoly (ZMod 2) β₀ ∣ fromBinPoly 665 := minpoly.dvd (ZMod 2) β₀ hβ₀_root
  have hcw_dvd : fromBinPoly 665 ∣ fromBinPoly 131201 := by
    refine fromBinPoly_dvd_of_mul_eq (p := 665) (q := 345) (w := 131201) ?_
    rw [← binMulFuel_eq 10 665 345 (by decide)]
    decide
  have hgdvd : Coding.bchGenPoly (ZMod 2) 73 β₀ 3 1 ∣ fromBinPoly 131201 :=
    hgen ▸ hmin_dvd.trans hcw_dvd
  let c : Fin 73 → ZMod 2 := polyToCodeword 73 (fromBinPoly 131201)
  have hdeg : (fromBinPoly 131201).degree < (73 : WithBot ℕ) :=
    degree_fromBinPoly_lt (by decide : 131201 < 2 ^ 73)
  have hc_mem : c ∈ Coding.bchCode (ZMod 2) 73 β₀ 3 1 := by
    rw [Coding.bchCode_def]
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg hgdvd
  have h131201 : (131201 : ℕ) = (1 ^^^ (2 ^ 7 * 1)) ^^^ (2 ^ 17 * 1) := by decide
  have hpoly : fromBinPoly 131201 = 1 + Polynomial.X ^ 7 + Polynomial.X ^ 17 := by
    rw [h131201, fromBinPoly_xor, fromBinPoly_xor, fromBinPoly_two_pow_mul,
      fromBinPoly_two_pow_mul, fromBinPoly_one_eq, mul_one, mul_one]
  have hsupp : Finset.univ.filter (fun i : Fin 73 ↦ c i ≠ 0) =
      ({⟨0, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩} : Finset (Fin 73)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, c, polyToCodeword_apply, hpoly, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_X_pow]
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 7 ∨ (i : ℕ) = 17 ∨
        ((i : ℕ) ≠ 0 ∧ (i : ℕ) ≠ 7 ∧ (i : ℕ) ≠ 17) := by omega
    rcases hi with h0 | h7 | h17 | ⟨h0, h7, h17⟩
    · simp [Fin.ext_iff, h0]
    · simp [Fin.ext_iff, h7]
    · simp [Fin.ext_iff, h17]
    · simp [Fin.ext_iff, h0, h7, h17]
  have hc_wt : hammingNorm c = 3 := by
    rw [hammingNorm, hsupp, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hc_wt
    omega
  have hd_le₀ :
      (Coding.bchCode (ZMod 2) 73 β₀ 3 1 : Set (Fin 73 → ZMod 2)).hammingMinDist ≤ 3 := by
    simpa [hc_wt] using
      Set.hammingMinDist_le_hammingNorm
        (Coding.bchCode (ZMod 2) 73 β₀ 3 1).zero_mem hc_mem hc_ne
  have hd_le :
      (Coding.bchCode (ZMod 2) 73 β 3 1 : Set (Fin 73 → ZMod 2)).hammingMinDist ≤ 3 := by
    rw [hammingMinDist_bchCode_eq_of_isPrimitiveRoot (F := ZMod 2) hβ hβ₀_prim 3 1]
    exact hd_le₀
  have hd3 :
      (Coding.bchCode (ZMod 2) 73 β 3 1 : Set (Fin 73 → ZMod 2)).hammingMinDist = 3 :=
    le_antisymm hd_le hmain.2.1
  exact ⟨hmain.1, hd3, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

/-- Concrete `GaloisField 2 9` witness for Example 5.6 (`s = 3`, `[73, 64, 3]` and
`[74, 64, 4]`). -/
theorem example_typeTwo_s3_galoisField :
    ∃ β : GaloisField 2 9, IsPrimitiveRoot β 73 ∧
      let C := Coding.bchCode (ZMod 2) 73 β 3 1
      let Cbar := parityExtension C
      Module.finrank (ZMod 2) C = 64 ∧
        (C : Set (Fin 73 → ZMod 2)).hammingMinDist = 3 ∧
        Module.finrank (ZMod 2) Cbar = 64 ∧
        (Cbar : Set (Option (Fin 73) → ZMod 2)).hammingMinDist = 4 ∧
        IsDistanceOptimal Cbar := by
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeTwo_galoisField (s := 3) (by decide)
  exact ⟨β, hβ, example_typeTwo_s3 hβ⟩

end TypeTwoExamples

end Papers.arxiv_2510_22259
