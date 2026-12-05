module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2510_22259.BchEquiv
public import Papers.arxiv_2510_22259.TwentyOneOptimal
public import Papers.arxiv_2510_22259.TypeThreeDualWeights

import Mathlib.Tactic.Linarith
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
# Section 6: The Third Type of Binary BCH Codes and Their Related Codes

This module formalizes Section 6 of `arXiv:2510.22259v1` (`n = (4^s - 1) / 3`)
unconditionally under standard Lean axioms, together with Section 8 Open Problem 8.4:

- Primitive `n`-th roots of unity `β = α^3` in `𝔽_{2^{2s}}` and existence in `GaloisField 2 (2 * s)`
  (`isPrimitiveRoot_typeThree_of_primitive`, `exists_isPrimitiveRoot_typeThree_galoisField`).
- Order of `2` modulo `n` and Aly–Klappenecker–Sarvepalli coset leaders (Lemma 6.1:
  `lem_sec5_of_three_le`, `lem_sec5`).
- Parameters and dual weight enumerator of `C_{(2, n, 3, 1)}` (Theorem 6.2: `thm_five1_of_three_le`,
  `thm_five1`; Examples 6.3–6.4).
- Distance-optimality and five-weight dual weight enumerator of `\overline{C_{(2, n, 3, 1)}}`
  (Theorem 6.5: `thm_five2_of_three_le`, `thm_five2`; Examples 6.6–6.7).
- Bounds on `C_{(2, n, 5, 1)}` (`s ≥ 4`) and distance-optimality of `\overline{C_{(2, n, 5, 1)}}`
  (`s ≥ 5`) (Theorem 6.8: `thm_s61`), Conjecture 6.9 (`ConjTypeThreeFiveOne`), Remark 6.10
  (`rem_typeThree_five_one`), Examples 6.11–6.12 (`s = 3` `[21, 12, 5]` / `[22, 12, 6]` and `s = 4`
  `[85, 69, 5]` / `[86, 69, 6]`), and Section 8 Open Problem 8.4 (`OpenProblemFour`).
-/

public section

namespace Papers.arxiv_2510_22259

open Finset Polynomial TauCeti

/-! ### 1. Primitive roots and cyclotomic cosets (`n = (4^s - 1) / 3`) -/

section TypeThreeRootsAndCosets

/-- If `α` is a primitive `(2 ^ (2 * s) - 1)`-th root of unity (`s ≥ 1`), then `α ^ 3` is a
primitive `((4 ^ s - 1) / 3)`-th root of unity. -/
theorem isPrimitiveRoot_typeThree_of_primitive {K : Type*} [CommMonoid K] {s : ℕ} (hs : 1 ≤ s)
    {α : K} (hα : IsPrimitiveRoot α (2 ^ (2 * s) - 1)) :
    IsPrimitiveRoot (α ^ 3) ((4 ^ s - 1) / 3) := by
  have hpos : 0 < 2 ^ (2 * s) - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
  have hprod : 2 ^ (2 * s) - 1 = 3 * ((4 ^ s - 1) / 3) := by
    rw [three_mul_typeThree_n s, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  exact hα.pow hpos hprod

/-- Every finite field of cardinality `2 ^ (2 * s)` (`s ≥ 1`) contains a primitive
`((4 ^ s - 1) / 3)`-th root of unity. -/
theorem exists_isPrimitiveRoot_typeThree_of_card {K : Type*} [Field K] [Fintype K] {s : ℕ}
    (hs : 1 ≤ s) (hcard : Fintype.card K = 2 ^ (2 * s)) :
    ∃ β : K, IsPrimitiveRoot β ((4 ^ s - 1) / 3) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = 2 ^ (2 * s) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  have hg_prim : IsPrimitiveRoot (g : K) (2 ^ (2 * s) - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (hord ▸ IsPrimitiveRoot.orderOf g)
  exact ⟨(g : K) ^ 3, isPrimitiveRoot_typeThree_of_primitive hs hg_prim⟩

/-- For `s ≥ 1`, `GaloisField 2 (2 * s)` contains a primitive `((4 ^ s - 1) / 3)`-th root of
unity. -/
theorem exists_isPrimitiveRoot_typeThree_galoisField {s : ℕ} (hs : 1 ≤ s) :
    ∃ β : GaloisField 2 (2 * s), IsPrimitiveRoot β ((4 ^ s - 1) / 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 (2 * s)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 (2 * s)) = 2 ^ (2 * s) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (2 * s) (by omega)
  exact exists_isPrimitiveRoot_typeThree_of_card hs hcard

private lemma typeThree_two_mul_lt_n {s : ℕ} (hs : 3 ≤ s) :
    2 * s < (4 ^ s - 1) / 3 := by
  have h3n := three_mul_typeThree_n s
  have hlin : 6 * s + 4 ≤ 4 ^ s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ']
      omega
  generalize hx : 4 ^ s = x at h3n hlin ⊢
  omega

private lemma typeThree_four_mul_lt_n {s : ℕ} (hs : 3 ≤ s) :
    4 * s < (4 ^ s - 1) / 3 := by
  have h3n := three_mul_typeThree_n s
  have hlin : 12 * s + 4 ≤ 4 ^ s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ']
      omega
  generalize hx : 4 ^ s = x at h3n hlin ⊢
  omega

/-- Cyclotomic coset structure for `n = (4 ^ s - 1) / 3` when `3 ≤ s`: `ord_n(2) = 2 * s`, and
every odd `i` with `1 ≤ i ≤ 2 ^ s / 3` is a coset leader with `|C_i| = 2 * s`. -/
theorem lem_sec5_of_three_le {s : ℕ} (hs : 3 ≤ s) :
    orderOf (2 : ZMod ((4 ^ s - 1) / 3)) = 2 * s ∧
      ∀ i : ℕ, Odd i → 1 ≤ i → i ≤ 2 ^ s / 3 →
        (i < (4 ^ s - 1) / 3 ∧
          ZMod.IsCosetLeader ((4 ^ s - 1) / 3) 2 (i : ZMod ((4 ^ s - 1) / 3))) ∧
        #(ZMod.cyclotomicCoset ((4 ^ s - 1) / 3) 2 (i : ZMod ((4 ^ s - 1) / 3))) = 2 * s := by
  set n := (4 ^ s - 1) / 3
  have hn_pos : 0 < n := typeThree_n_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hord : orderOf (2 : ZMod n) = 2 * s := orderOf_two_typeThree (by omega)
  refine ⟨hord, fun i hi_odd hi1 hi_le ↦ ?_⟩
  have h3n := three_mul_typeThree_n s
  have h4eq : 4 ^ s = 2 ^ (2 * s) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h2s : 8 ≤ 2 ^ s := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hs)
  have h2sq : 8 * 2 ^ s ≤ 2 ^ (2 * s) := by
    rw [show 2 * s = s + s by ring, pow_add]
    exact Nat.mul_le_mul_right (2 ^ s) h2s
  have hn_lo : 2 ^ (orderOf (2 : ZMod n) / 2) < n := by
    rw [hord, show 2 * s / 2 = s by omega]
    omega
  have hn_hi : n ≤ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [hord]
    have hpos : 0 < 2 ^ (2 * s) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
    exact Nat.le_of_dvd hpos (typeThree_n_dvd s)
  have hs_lt : i < n := by
    have : i ≤ 2 ^ s := hi_le.trans (Nat.div_le_self _ _)
    omega
  have hs_hi : i ≤ n * 2 ^ ((orderOf (2 : ZMod n) + 1) / 2) /
      (2 ^ orderOf (2 : ZMod n) - 1) := by
    rw [hord, show (2 * s + 1) / 2 = s by omega, ← h4eq, ← h3n, mul_comm 3 n,
      Nat.mul_div_mul_left _ _ hn_pos]
    exact hi_le
  have haks := lem_aks (typeThree_n_odd (by omega)) (by decide) hn_lo hn_hi hi1 hs_lt hs_hi
  have hnot2 : ¬ 2 ∣ i := by obtain ⟨k, rfl⟩ := hi_odd; omega
  exact ⟨haks.2 hnot2, haks.1.trans hord⟩

/-- **Lemma 6.1 (`lem-sec5`)**: for `s ≥ 4` and `n = (4^s - 1) / 3`, `ord_n(2) = 2s`, and every odd
`i` with `1 ≤ i ≤ 2^s / 3` is a coset leader with `|C_i| = 2s`. -/
theorem lem_sec5 {s : ℕ} (hs : 4 ≤ s) :
    orderOf (2 : ZMod ((4 ^ s - 1) / 3)) = 2 * s ∧
      ∀ i : ℕ, Odd i → 1 ≤ i → i ≤ 2 ^ s / 3 →
        (i < (4 ^ s - 1) / 3 ∧
          ZMod.IsCosetLeader ((4 ^ s - 1) / 3) 2 (i : ZMod ((4 ^ s - 1) / 3))) ∧
        #(ZMod.cyclotomicCoset ((4 ^ s - 1) / 3) 2 (i : ZMod ((4 ^ s - 1) / 3))) = 2 * s :=
  lem_sec5_of_three_le (by omega)

private lemma typeThree_one_three_cosets {s : ℕ} (hs : 4 ≤ s) :
    let n := (4 ^ s - 1) / 3
    0 < n ∧ (1 : ZMod n) ≠ 3 ∧
      Disjoint (ZMod.cyclotomicCoset n 2 (1 : ZMod n))
        (ZMod.cyclotomicCoset n 2 (3 : ZMod n)) ∧
      #(ZMod.cyclotomicCoset n 2 (1 : ZMod n)) = 2 * s ∧
      #(ZMod.cyclotomicCoset n 2 (3 : ZMod n)) = 2 * s := by
  intro n
  have hn_pos : 0 < n := typeThree_n_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have h2s : 16 ≤ 2 ^ s := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hs)
  have h4s_lt_n : 4 * s < n := typeThree_four_mul_lt_n (by omega)
  have hlem1 := (lem_sec5 hs).2 1 odd_one (by omega) (by omega)
  have hlem3 := (lem_sec5 hs).2 3 (by decide) (by omega) (by omega)
  have hcop : Nat.Coprime 2 n := typeThree_n_odd (by omega)
  have hdisj : Disjoint (ZMod.cyclotomicCoset n 2 (1 : ZMod n))
      (ZMod.cyclotomicCoset n 2 (3 : ZMod n)) := by
    simpa using disjoint_cyclotomicCoset_of_isCosetLeader hcop hlem1.1 hlem3.1 (by decide)
  have h1val : (1 : ZMod n).val = 1 := by
    have := ZMod.val_natCast_of_lt (by omega : 1 < n); simpa using this
  have h3val : (3 : ZMod n).val = 3 := by
    have := ZMod.val_natCast_of_lt (by omega : 3 < n); simpa using this
  have hne13 : (1 : ZMod n) ≠ 3 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [h1val, h3val] at hv
    exact (by decide : 1 ≠ 3) hv
  exact ⟨hn_pos, hne13, hdisj, by simpa using hlem1.2, by simpa using hlem3.2⟩

end TypeThreeRootsAndCosets

/-! ### 2. Parameters of `C_{(2, n, 3, 1)}` and its dual (`thm_five1` and Examples 6.3–6.4) -/

section TypeThreeThreeOne

private lemma pless_rhs_typeThree_pos {s : ℕ} (hs : 3 ≤ s) :
    let n : ℕ := (4 ^ s - 1) / 3
    let w1 : ℕ := typeThreeDualWt1 s
    let w2 : ℕ := typeThreeDualWt2 s
    8 * ((w1 : ℤ) ^ 3 * (n : ℤ) + (w2 : ℤ) ^ 3 * (2 * (n : ℤ))) <
      ((2 ^ (2 * s) : ℕ) : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) + 3)) := by
  intro n w1 w2
  set u := 2 ^ s
  have hu8 : 8 ≤ u := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hs)
  have huz : (8 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu8
  have h2s_eq : 2 ^ (2 * s) = u ^ 2 := by rw [show 2 * s = s * 2 by ring, pow_mul]
  have h4s_eq : 4 ^ s = u ^ 2 := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, h2s_eq]
  have h2s1_eq : 2 * 2 ^ (2 * s - 1) = u ^ 2 := by
    rw [← pow_succ', show 2 * s - 1 + 1 = 2 * s by omega, h2s_eq]
  have hs1_eq : 2 * 2 ^ (s - 1) = u := by
    rw [← pow_succ', show s - 1 + 1 = s by omega]
  have h3n_z : 3 * (n : ℤ) = (u : ℤ) ^ 2 - 1 := by
    have h3n := three_mul_typeThree_n s
    have h4s1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
    have h3n_cast : ((3 * ((4 ^ s - 1) / 3) : ℕ) : ℤ) = ((4 ^ s - 1 : ℕ) : ℤ) :=
      congrArg Nat.cast h3n
    rw [Nat.cast_mul, Nat.cast_ofNat] at h3n_cast
    have h4s_z : ((4 ^ s : ℕ) : ℤ) = (u : ℤ) ^ 2 := by exact_mod_cast h4s_eq
    rw [Nat.cast_sub h4s1, Nat.cast_one, h4s_z] at h3n_cast
    exact h3n_cast
  have h2s_z : ((2 ^ (2 * s) : ℕ) : ℤ) = (u : ℤ) ^ 2 := by exact_mod_cast h2s_eq
  by_cases he : Even s
  · have hw1_3 := three_mul_typeThreeDualWt1 (by omega : 2 ≤ s)
    have hw2_3 := three_mul_typeThreeDualWt2 (by omega : 2 ≤ s)
    simp only [he, ↓reduceIte] at hw1_3 hw2_3
    have hw1_z : 6 * (w1 : ℤ) = (u : ℤ) ^ 2 + 2 * (u : ℤ) := by
      have h6 : 6 * w1 = u ^ 2 + 2 * u := by
        rw [show 6 * w1 = 2 * (3 * w1) by ring, hw1_3, mul_add, h2s1_eq,
          show 2 * 2 ^ s = 2 * u from rfl]
      exact_mod_cast h6
    have hw2_z : 6 * (w2 : ℤ) = (u : ℤ) ^ 2 - (u : ℤ) := by
      have hsub : u ≤ u ^ 2 := by nlinarith
      have h6 : 6 * w2 = u ^ 2 - u := by
        rw [show 6 * w2 = 2 * (3 * w2) by ring, hw2_3, Nat.mul_sub_left_distrib, h2s1_eq, hs1_eq]
      zify [hsub] at h6
      exact h6
    have hpoly : 27 * (((2 ^ (2 * s) : ℕ) : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) + 3)) -
        8 * ((w1 : ℤ) ^ 3 * (n : ℤ) + (w2 : ℤ) ^ 3 * (2 * (n : ℤ)))) =
        (u : ℤ) ^ 2 * ((u : ℤ) - 4) * ((u : ℤ) - 1) * ((u : ℤ) + 1) * ((u : ℤ) + 2) := by
      rw [h2s_z]
      linear_combination
        ((u : ℤ) ^ 2 * ((3 * (n : ℤ)) ^ 2 + 3 * (n : ℤ) * ((u : ℤ) ^ 2 - 1) +
            ((u : ℤ) ^ 2 - 1) ^ 2) +
          9 * (u : ℤ) ^ 2 * (3 * (n : ℤ) + (u : ℤ) ^ 2 - 1) -
          ((u : ℤ) ^ 6 + 6 * (u : ℤ) ^ 4 + 2 * (u : ℤ) ^ 3)) * h3n_z -
        (n : ℤ) * (36 * (w1 : ℤ) ^ 2 + 6 * (w1 : ℤ) * ((u : ℤ) ^ 2 + 2 * (u : ℤ)) +
          ((u : ℤ) ^ 2 + 2 * (u : ℤ)) ^ 2) * hw1_z -
        2 * (n : ℤ) * (36 * (w2 : ℤ) ^ 2 + 6 * (w2 : ℤ) * ((u : ℤ) ^ 2 - (u : ℤ)) +
          ((u : ℤ) ^ 2 - (u : ℤ)) ^ 2) * hw2_z
    have hpos : 0 < (u : ℤ) ^ 2 * ((u : ℤ) - 4) * ((u : ℤ) - 1) * ((u : ℤ) + 1) *
        ((u : ℤ) + 2) := by
      have h1 : (0 : ℤ) < (u : ℤ) - 4 := by omega
      have h2 : (0 : ℤ) < (u : ℤ) - 1 := by omega
      positivity
    linarith
  · have hw1_3 := three_mul_typeThreeDualWt1 (by omega : 2 ≤ s)
    have hw2_3 := three_mul_typeThreeDualWt2 (by omega : 2 ≤ s)
    simp only [he, ↓reduceIte] at hw1_3 hw2_3
    have hw1_z : 6 * (w1 : ℤ) = (u : ℤ) ^ 2 - 2 * (u : ℤ) := by
      have hle : 2 * u ≤ u ^ 2 := by nlinarith
      have h6 : 6 * w1 = u ^ 2 - 2 * u := by
        rw [show 6 * w1 = 2 * (3 * w1) by ring, hw1_3, Nat.mul_sub_left_distrib, h2s1_eq,
          show 2 * 2 ^ s = 2 * u from rfl]
      zify [hle] at h6
      exact h6
    have hw2_z : 6 * (w2 : ℤ) = (u : ℤ) ^ 2 + (u : ℤ) := by
      have h6 : 6 * w2 = u ^ 2 + u := by
        rw [show 6 * w2 = 2 * (3 * w2) by ring, hw2_3, mul_add, h2s1_eq, hs1_eq]
      exact_mod_cast h6
    have hpoly : 27 * (((2 ^ (2 * s) : ℕ) : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) + 3)) -
        8 * ((w1 : ℤ) ^ 3 * (n : ℤ) + (w2 : ℤ) ^ 3 * (2 * (n : ℤ)))) =
        (u : ℤ) ^ 2 * ((u : ℤ) - 2) * ((u : ℤ) - 1) * ((u : ℤ) + 1) * ((u : ℤ) + 4) := by
      rw [h2s_z]
      linear_combination
        ((u : ℤ) ^ 2 * ((3 * (n : ℤ)) ^ 2 + 3 * (n : ℤ) * ((u : ℤ) ^ 2 - 1) +
            ((u : ℤ) ^ 2 - 1) ^ 2) +
          9 * (u : ℤ) ^ 2 * (3 * (n : ℤ) + (u : ℤ) ^ 2 - 1) -
          ((u : ℤ) ^ 6 + 6 * (u : ℤ) ^ 4 - 2 * (u : ℤ) ^ 3)) * h3n_z -
        (n : ℤ) * (36 * (w1 : ℤ) ^ 2 + 6 * (w1 : ℤ) * ((u : ℤ) ^ 2 - 2 * (u : ℤ)) +
          ((u : ℤ) ^ 2 - 2 * (u : ℤ)) ^ 2) * hw1_z -
        2 * (n : ℤ) * (36 * (w2 : ℤ) ^ 2 + 6 * (w2 : ℤ) * ((u : ℤ) ^ 2 + (u : ℤ)) +
          ((u : ℤ) ^ 2 + (u : ℤ)) ^ 2) * hw2_z
    have hpos : 0 < (u : ℤ) ^ 2 * ((u : ℤ) - 2) * ((u : ℤ) - 1) * ((u : ℤ) + 1) *
        ((u : ℤ) + 4) := by
      have h1 : (0 : ℤ) < (u : ℤ) - 2 := by omega
      have h2 : (0 : ℤ) < (u : ℤ) - 1 := by omega
      positivity
    linarith

/-- Parameters and dual weight distribution of `C_{(2, n, 3, 1)}` for `n = (4^s - 1) / 3` and all
`s ≥ 3` (including `s = 3`, `n = 21`, as well as `s ≥ 4` in Theorem 6.2). -/
theorem thm_five1_of_three_le {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {s : ℕ}
    (hs : 3 ≤ s) (hcard : Fintype.card K = 2 ^ (2 * s))
    {β : K} (hβ : IsPrimitiveRoot β ((4 ^ s - 1) / 3)) :
    let n := (4 ^ s - 1) / 3
    let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 3 1
    let D := Submodule.euclideanDual C
    Module.finrank (ZMod 2) C = n - 2 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 3 ∧
      Module.finrank (ZMod 2) D = 2 * s ∧
      (D : Set (Fin n → ZMod 2)).hammingMinDist =
        min (typeThreeDualWt1 s) (typeThreeDualWt2 s) ∧
      ∀ w : ℕ,
        (D : Set (Fin n → ZMod 2)).weightDistribution w =
          if w = 0 then 1
          else if w = typeThreeDualWt1 s then n
          else if w = typeThreeDualWt2 s then 2 * n
          else 0 := by
  dsimp only
  set n := (4 ^ s - 1) / 3
  have hn_pos : 0 < n := typeThree_n_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  set C := Coding.bchCode (ZMod 2) n β 3 1
  set D := Submodule.euclideanDual C
  have h2s : 8 ≤ 2 ^ s := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hs)
  have hcoset1 : #(ZMod.cyclotomicCoset n 2 (1 : ZMod n)) = 2 * s := by
    simpa using ((lem_sec5_of_three_le hs).2 1 odd_one (by omega) (by omega)).2
  have hdim : Module.finrank (ZMod 2) C = n - 2 * s := by
    have hfin := finrank_bchCode_of_coset_reps (F := ZMod 2) hβ (δ := 3) (b := 1)
      (T := {(1 : ZMod n)})
      (fun j hj ↦ by
        refine ⟨1, Finset.mem_singleton_self _, ZMod.mem_cyclotomicCoset.mpr ?_⟩
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩)
      (fun γ hγ ↦ by
        rw [Finset.mem_singleton.mp hγ]
        exact ⟨0, by decide, by simpa using ZMod.self_mem_cyclotomicCoset n 2 (1 : ZMod n)⟩)
      (by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _)
    rw [ZMod.card 2, Finset.sum_singleton, hcoset1] at hfin
    exact hfin
  have h2s_lt_n : 2 * s < n := typeThree_two_mul_lt_n hs
  have hdual_dim : Module.finrank (ZMod 2) D = 2 * s := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    rw [hdim, Fintype.card_fin] at hsum
    exact Nat.add_left_cancel (hsum.trans (Nat.sub_add_cancel h2s_lt_n.le).symm)
  have hdual_wt : ∀ w : ℕ, (D : Set (Fin n → ZMod 2)).weightDistribution w =
      if w = 0 then 1
      else if w = typeThreeDualWt1 s then n
      else if w = typeThreeDualWt2 s then 2 * n
      else 0 :=
    fun w ↦ weightDistribution_bchCode_typeThree_dual (by omega) hcard hβ w
  obtain ⟨hw1_pos, hw2_pos, hw1_ne⟩ := typeThreeDualWt_pos_and_ne (by omega : 2 ≤ s)
  set w1 := typeThreeDualWt1 s
  set w2 := typeThreeDualWt2 s
  have h3n := three_mul_typeThree_n s
  have h4eq : 4 ^ s = 2 ^ (2 * s) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h2s1 : 2 * 2 ^ (2 * s - 1) = 2 ^ (2 * s) := by
    rw [← pow_succ', show 2 * s - 1 + 1 = 2 * s by omega]
  have hs1 : 2 * 2 ^ (s - 1) = 2 ^ s := by
    rw [← pow_succ', show s - 1 + 1 = s by omega]
  have h4s1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
  have h2sq : 8 * 2 ^ s ≤ 2 ^ (2 * s) := by
    rw [show 2 * s = s + s by ring, pow_add]
    exact Nat.mul_le_mul_right (2 ^ s) h2s
  have hle1 : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle2 : 2 ^ (s - 1) ≤ 2 ^ (2 * s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw1_le_n : w1 ≤ n := by
    have h1 := three_mul_typeThreeDualWt1 (by omega : 2 ≤ s)
    dsimp only [w1, n]
    generalize hm : (4 ^ s - 1) / 3 = m at h3n ⊢
    generalize ha : typeThreeDualWt1 s = a at h1 ⊢
    by_cases he : Even s <;> simp only [he, ↓reduceIte] at h1 <;> omega
  have hw2_le_n : w2 ≤ n := by
    have h2 := three_mul_typeThreeDualWt2 (by omega : 2 ≤ s)
    dsimp only [w2, n]
    generalize hm : (4 ^ s - 1) / 3 = m at h3n ⊢
    generalize hb : typeThreeDualWt2 s = b at h2 ⊢
    by_cases he : Even s <;> simp only [he, ↓reduceIte] at h2 <;> omega
  have hdual_d : (D : Set (Fin n → ZMod 2)).hammingMinDist = min w1 w2 := by
    refine hammingMinDist_eq_of_weightDistribution (lt_min hw1_pos hw2_pos)
      (fun w hw0 hlt ↦ ?_) ?_
    · rw [hdual_wt w, ite_eq_right_iff.mpr fun h ↦ absurd h hw0.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hlt (min_le_left _ _)).ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hlt (min_le_right _ _)).ne]
    · rw [hdual_wt (min w1 w2), ite_eq_right_iff.mpr fun h ↦ absurd h (lt_min hw1_pos hw2_pos).ne']
      rcases le_total w1 w2 with hle | hle
      · rw [min_eq_left hle, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hn_pos
      · rw [min_eq_right hle, ite_eq_right_iff.mpr fun h ↦ absurd h hw1_ne.symm,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; omega
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hd_ge : 3 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist :=
    Coding.bch_le_hammingMinDist_bchCode (ZMod 2) hβ hC_ne
  have hA1 : (C : Set (Fin n → ZMod 2)).weightDistribution 1 = 0 :=
    weightDistribution_eq_zero_of_lt_hammingMinDist (by decide) (by omega)
  have hA2 : (C : Set (Fin n → ZMod 2)).weightDistribution 2 = 0 :=
    weightDistribution_eq_zero_of_lt_hammingMinDist (by decide) (by omega)
  have hpless := eight_mul_sum_cube_mul_weightDistribution_of_euclideanDual_one_eq_zero (C := D)
    (by simpa [D, Submodule.euclideanDual_euclideanDual] using hA1)
  rw [Fintype.card_fin, hdual_dim, show Submodule.euclideanDual D = C from
    Submodule.euclideanDual_euclideanDual C, hA2] at hpless
  have hsum_eval : ∑ j ∈ Finset.range (n + 1),
      (j : ℤ) ^ 3 * ((D : Set (Fin n → ZMod 2)).weightDistribution j : ℤ) =
      (w1 : ℤ) ^ 3 * (n : ℤ) + (w2 : ℤ) ^ 3 * (2 * (n : ℤ)) := by
    have hw1_mem : w1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hw2_mem : w2 ∈ (Finset.range (n + 1)).erase w1 :=
      Finset.mem_erase.mpr ⟨hw1_ne.symm, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hw1_mem, ← Finset.add_sum_erase _ _ hw2_mem]
    have hrest : ∑ j ∈ ((Finset.range (n + 1)).erase w1).erase w2,
        (j : ℤ) ^ 3 * ((D : Set (Fin n → ZMod 2)).weightDistribution j : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj2 := Finset.mem_erase.mp hj
      have hj1 := Finset.mem_erase.mp hj2.2
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [hdual_wt j, ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj1.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj2.1]
        simp
    have hBw1 : (D : Set (Fin n → ZMod 2)).weightDistribution w1 = n := by
      rw [hdual_wt w1, ite_eq_right_iff.mpr fun h ↦ absurd h hw1_pos.ne',
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hBw2 : (D : Set (Fin n → ZMod 2)).weightDistribution w2 = 2 * n := by
      rw [hdual_wt w2, ite_eq_right_iff.mpr fun h ↦ absurd h hw2_pos.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h hw1_ne.symm,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hrest, add_zero, hBw1, hBw2]; push_cast; ring
  rw [hsum_eval] at hpless
  have hrhs : 8 * ((w1 : ℤ) ^ 3 * (n : ℤ) + (w2 : ℤ) ^ 3 * (2 * (n : ℤ))) <
      ((2 ^ (2 * s) : ℕ) : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) + 3)) :=
    pless_rhs_typeThree_pos hs
  push_cast at hrhs
  have hA3_pos : 0 < (C : Set (Fin n → ZMod 2)).weightDistribution 3 := by
    by_contra h0
    have hA3_zero : (C : Set (Fin n → ZMod 2)).weightDistribution 3 = 0 := by omega
    rw [hA3_zero] at hpless
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero] at hpless
    linarith
  obtain ⟨x, hx, hxwt⟩ :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hA3_pos.ne'
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hxwt; omega
  have hd_le : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ 3 := by
    simpa [hxwt] using Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
  exact ⟨hdim, le_antisymm hd_le hd_ge, hdual_dim, hdual_d, hdual_wt⟩

/-- **Theorem 6.2 (`thm-five1`)**: for `s ≥ 4`, `n = (4^s - 1) / 3`, and a primitive `n`-th root
of unity `β ∈ K` (`|K| = 2^{2s}`), `C_{(2, n, 3, 1)}` has parameters `[n, n - 2s, 3]`, and
`(C_{(2, n, 3, 1)})^⊥` has parameters `[n, 2s, min w_1 w_2]` and weight distribution
`B_0 = 1`, `B_{w_1} = n`, `B_{w_2} = 2n`. -/
theorem thm_five1 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {s : ℕ} (hs : 4 ≤ s)
    (hcard : Fintype.card K = 2 ^ (2 * s))
    {β : K} (hβ : IsPrimitiveRoot β ((4 ^ s - 1) / 3)) :
    let n := (4 ^ s - 1) / 3
    let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 3 1
    let D := Submodule.euclideanDual C
    Module.finrank (ZMod 2) C = n - 2 * s ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist = 3 ∧
      Module.finrank (ZMod 2) D = 2 * s ∧
      (D : Set (Fin n → ZMod 2)).hammingMinDist =
        min (typeThreeDualWt1 s) (typeThreeDualWt2 s) ∧
      ∀ w : ℕ,
        (D : Set (Fin n → ZMod 2)).weightDistribution w =
          if w = 0 then 1
          else if w = typeThreeDualWt1 s then n
          else if w = typeThreeDualWt2 s then 2 * n
          else 0 :=
  thm_five1_of_three_le (by omega) hcard hβ

/-- **Example 6.3 (`s = 3`)**: `C_{(2, 21, 3, 1)}` has parameters `[21, 15, 3]`, and its dual has
parameters `[21, 6, 8]` and weight enumerator `1 + 21z^8 + 42z^{12}`. -/
theorem ex_typeThree_s3 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = 2 ^ 6) {β : K} (hβ : IsPrimitiveRoot β 21) :
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 21 β 3 1) = 15 ∧
    (Coding.bchCode (ZMod 2) 21 β 3 1 : Set (Fin 21 → ZMod 2)).hammingMinDist = 3 ∧
    Module.finrank (ZMod 2) (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 21 β 3 1)) = 6 ∧
    (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 21 β 3 1) :
      Set (Fin 21 → ZMod 2)).hammingMinDist = 8 ∧
    ∀ w : ℕ,
      (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 21 β 3 1) :
        Set (Fin 21 → ZMod 2)).weightDistribution w =
        if w = 0 then 1 else if w = 8 then 21 else if w = 12 then 42 else 0 := by
  have hodd3 : ¬ Even 3 := by decide
  simpa [typeThreeDualWt1_def, typeThreeDualWt2_def, hodd3] using
    thm_five1_of_three_le (K := K) (s := 3) (by decide) hcard hβ

/-- Concrete `GaloisField 2 6` witness for Example 6.3 (`s = 3`). -/
theorem exists_ex_typeThree_s3_galoisField :
    ∃ β : GaloisField 2 6, IsPrimitiveRoot β 21 ∧
      Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 21 β 3 1) = 15 ∧
      (Coding.bchCode (ZMod 2) 21 β 3 1 : Set (Fin 21 → ZMod 2)).hammingMinDist = 3 ∧
      Module.finrank (ZMod 2) (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 21 β 3 1)) = 6 ∧
      (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 21 β 3 1) :
        Set (Fin 21 → ZMod 2)).hammingMinDist = 8 ∧
      ∀ w : ℕ,
        (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 21 β 3 1) :
          Set (Fin 21 → ZMod 2)).weightDistribution w =
          if w = 0 then 1 else if w = 8 then 21 else if w = 12 then 42 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 6) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 6) = 2 ^ 6 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 6 (by decide)
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeThree_galoisField (s := 3) (by decide)
  rw [show (4 ^ 3 - 1) / 3 = 21 by decide] at hβ
  exact ⟨β, hβ, ex_typeThree_s3 hcard hβ⟩

/-- **Example 6.4 (`s = 4`)**: `C_{(2, 85, 3, 1)}` has parameters `[85, 77, 3]`, and its dual has
parameters `[85, 8, 40]` and weight enumerator `1 + 170z^{40} + 85z^{48}`. -/
theorem ex_typeThree_s4 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = 2 ^ 8) {β : K} (hβ : IsPrimitiveRoot β 85) :
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 85 β 3 1) = 77 ∧
    (Coding.bchCode (ZMod 2) 85 β 3 1 : Set (Fin 85 → ZMod 2)).hammingMinDist = 3 ∧
    Module.finrank (ZMod 2) (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 85 β 3 1)) = 8 ∧
    (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 85 β 3 1) :
      Set (Fin 85 → ZMod 2)).hammingMinDist = 40 ∧
    ∀ w : ℕ,
      (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 85 β 3 1) :
        Set (Fin 85 → ZMod 2)).weightDistribution w =
        if w = 0 then 1 else if w = 40 then 170 else if w = 48 then 85 else 0 := by
  have heven4 : Even 4 := by decide
  have hw1 : typeThreeDualWt1 4 = 48 := by rw [typeThreeDualWt1_def]; simp [heven4]
  have hw2 : typeThreeDualWt2 4 = 40 := by rw [typeThreeDualWt2_def]; simp [heven4]
  have hmain := thm_five1 (K := K) (s := 4) le_rfl hcard hβ
  dsimp only at hmain
  rw [hw1, hw2] at hmain
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, fun w ↦ (hmain.2.2.2.2 w).trans ?_⟩
  by_cases h0 : w = 0
  · subst h0; decide
  · by_cases h40 : w = 40
    · subst h40; decide
    · by_cases h48 : w = 48
      · subst h48; decide
      · simp [h0, h40, h48]

/-- Concrete `GaloisField 2 8` witness for Example 6.4 (`s = 4`). -/
theorem exists_ex_typeThree_s4_galoisField :
    ∃ β : GaloisField 2 8, IsPrimitiveRoot β 85 ∧
      Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 85 β 3 1) = 77 ∧
      (Coding.bchCode (ZMod 2) 85 β 3 1 : Set (Fin 85 → ZMod 2)).hammingMinDist = 3 ∧
      Module.finrank (ZMod 2) (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 85 β 3 1)) = 8 ∧
      (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 85 β 3 1) :
        Set (Fin 85 → ZMod 2)).hammingMinDist = 40 ∧
      ∀ w : ℕ,
        (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 85 β 3 1) :
          Set (Fin 85 → ZMod 2)).weightDistribution w =
          if w = 0 then 1 else if w = 40 then 170 else if w = 48 then 85 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 8) = 2 ^ 8 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 8 (by decide)
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeThree_galoisField (s := 4) (by decide)
  rw [show (4 ^ 4 - 1) / 3 = 85 by decide] at hβ
  exact ⟨β, hβ, ex_typeThree_s4 hcard hβ⟩

end TypeThreeThreeOne

/-! ### 3. Distance-optimal extended codes `\overline{C_{(2, n, 3, 1)}}` (`thm_five2`) -/

section TypeThreeExtendedThreeOne

private lemma even_typeThreeDualWt {s : ℕ} (hs : 2 ≤ s) :
    Even (typeThreeDualWt1 s) ∧ Even (typeThreeDualWt2 s) := by
  have h1 := three_mul_typeThreeDualWt1 hs
  have h2 := three_mul_typeThreeDualWt2 hs
  have h2s1 : Even (2 ^ (2 * s - 1)) :=
    even_iff_two_dvd.mpr (dvd_pow_self 2 (show 2 * s - 1 ≠ 0 by omega))
  have hs0 : Even (2 ^ s) := even_iff_two_dvd.mpr (dvd_pow_self 2 (show s ≠ 0 by omega))
  have hs1 : Even (2 ^ (s - 1)) :=
    even_iff_two_dvd.mpr (dvd_pow_self 2 (show s - 1 ≠ 0 by omega))
  obtain ⟨a, ha⟩ := even_iff_two_dvd.mp h2s1
  obtain ⟨b, hb⟩ := even_iff_two_dvd.mp hs0
  obtain ⟨c, hc⟩ := even_iff_two_dvd.mp hs1
  by_cases he : Even s <;> simp only [he, ↓reduceIte] at h1 h2
  · exact ⟨even_iff_two_dvd.mpr ⟨(a + b) - typeThreeDualWt1 s, by omega⟩,
      even_iff_two_dvd.mpr ⟨(a - c) - typeThreeDualWt2 s, by omega⟩⟩
  · exact ⟨even_iff_two_dvd.mpr ⟨(a - b) - typeThreeDualWt1 s, by omega⟩,
      even_iff_two_dvd.mpr ⟨(a + c) - typeThreeDualWt2 s, by omega⟩⟩

private lemma typeThree_ext_weight_bounds {s : ℕ} (hs : 3 ≤ s) :
    let n := (4 ^ s - 1) / 3
    let w1 := typeThreeDualWt1 s
    let w2 := typeThreeDualWt2 s
    0 < w1 ∧ 0 < w2 ∧ w1 ≠ w2 ∧ w1 < n + 1 ∧ w2 < n + 1 ∧
      w1 ≠ n + 1 - w1 ∧ w1 ≠ n + 1 - w2 ∧ w2 ≠ n + 1 - w1 ∧ w2 ≠ n + 1 - w2 := by
  intro n w1 w2
  obtain ⟨hw1_pos, hw2_pos, hw1_ne⟩ := typeThreeDualWt_pos_and_ne (by omega : 2 ≤ s)
  have h1 := three_mul_typeThreeDualWt1 (by omega : 2 ≤ s)
  have h2 := three_mul_typeThreeDualWt2 (by omega : 2 ≤ s)
  have h3n := three_mul_typeThree_n s
  have h4eq : 4 ^ s = 2 ^ (2 * s) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h2s1 : 2 * 2 ^ (2 * s - 1) = 2 ^ (2 * s) := by
    rw [← pow_succ', show 2 * s - 1 + 1 = 2 * s by omega]
  have hs1 : 2 * 2 ^ (s - 1) = 2 ^ s := by
    rw [← pow_succ', show s - 1 + 1 = s by omega]
  have h2s : 8 ≤ 2 ^ s := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hs)
  have h2s_sub : 4 ≤ 2 ^ (s - 1) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2sq : 8 * 2 ^ s ≤ 2 ^ (2 * s) := by
    rw [show 2 * s = s + s by ring, pow_add]
    exact Nat.mul_le_mul_right (2 ^ s) h2s
  have h4s1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
  have hle1 : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle2 : 2 ^ (s - 1) ≤ 2 ^ (2 * s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  dsimp only [w1, w2, n]
  generalize hm : (4 ^ s - 1) / 3 = m at h3n ⊢
  generalize ha : typeThreeDualWt1 s = a at h1 hw1_pos hw1_ne ⊢
  generalize hb : typeThreeDualWt2 s = b at h2 hw2_pos hw1_ne ⊢
  by_cases he : Even s <;> simp only [he, ↓reduceIte] at h1 h2 <;>
    refine ⟨hw1_pos, hw2_pos, hw1_ne, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma thm_five2_dual_wt_arith {n w1 w2 : ℕ}
    (hw1_pos : 0 < w1) (hw2_pos : 0 < w2) (_hw1_ne : w1 ≠ w2)
    (hw1_lt : w1 < n + 1) (hw2_lt : w2 < n + 1)
    (h11 : w1 ≠ n + 1 - w1) (h12 : w1 ≠ n + 1 - w2)
    (h21 : w2 ≠ n + 1 - w1) (h22 : w2 ≠ n + 1 - w2) (w : ℕ) (hw : w ≤ n + 1) :
    (if w = 0 then 1 else if w = w1 then n else if w = w2 then 2 * n else 0) +
      (if n + 1 - w = 0 then 1 else if n + 1 - w = w1 then n
        else if n + 1 - w = w2 then 2 * n else 0) =
      if w = 0 then 1 else if w = w1 then n else if w = w2 then 2 * n
        else if w = n + 1 - w1 then n else if w = n + 1 - w2 then 2 * n
        else if w = n + 1 then 1 else 0 := by
  have hp {p : Prop} [Decidable p] {x y : ℕ} (h : p) : (if p then x else y) = x :=
    ite_eq_left_iff.mpr fun h' ↦ absurd h h'
  have hn {p : Prop} [Decidable p] {x y : ℕ} (h : ¬ p) : (if p then x else y) = y :=
    ite_eq_right_iff.mpr fun h' ↦ absurd h' h
  set w' := n + 1 - w
  have hw' : w' + w = n + 1 := Nat.sub_add_cancel hw
  by_cases h0 : w = 0
  · subst w; simp only [ite_true, hn (by omega : w' ≠ 0), hn (by omega : w' ≠ w1),
      hn (by omega : w' ≠ w2), add_zero]
  by_cases h_w1 : w = w1
  · subst w; simp only [hn h0, ite_true, hn (by omega : w' ≠ 0), hn (by omega : w' ≠ w1),
      hn (by omega : w' ≠ w2), add_zero]
  by_cases h_w2 : w = w2
  · subst w; simp only [hn h0, hn h_w1, ite_true, hn (by omega : w' ≠ 0), hn (by omega : w' ≠ w1),
      hn (by omega : w' ≠ w2), add_zero]
  by_cases h_u1 : w = n + 1 - w1
  · subst w; simp only [hn h0, hn h_w1, hn h_w2, ite_true, hn (by omega : w' ≠ 0),
      hp (by omega : w' = w1), zero_add]
  by_cases h_u2 : w = n + 1 - w2
  · subst w; simp only [hn h0, hn h_w1, hn h_w2, hn h_u1, ite_true, hn (by omega : w' ≠ 0),
      hn (by omega : w' ≠ w1), hp (by omega : w' = w2), zero_add]
  by_cases h_n1 : w = n + 1
  · subst w; simp only [hn h0, hn h_w1, hn h_w2, hn h_u1, hn h_u2, ite_true,
      hp (by omega : w' = 0), zero_add]
  simp only [hn h0, hn h_w1, hn h_w2, hn h_u1, hn h_u2, hn h_n1, hn (by omega : w' ≠ 0),
    hn (by omega : w' ≠ w1), hn (by omega : w' ≠ w2), add_zero]

/-- Parameters, distance-optimality, and five-weight dual enumerator of
`\overline{C_{(2, n, 3, 1)}}` for `n = (4^s - 1) / 3` and all `s ≥ 3` (including `s = 3`,
`n + 1 = 22`, as well as `s ≥ 4` in Theorem 6.5). -/
theorem thm_five2_of_three_le {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {s : ℕ}
    (hs : 3 ≤ s) (hcard : Fintype.card K = 2 ^ (2 * s))
    {β : K} (hβ : IsPrimitiveRoot β ((4 ^ s - 1) / 3)) :
    let n := (4 ^ s - 1) / 3
    let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
    let Cbar := parityExtension (Coding.bchCode (ZMod 2) n β 3 1)
    let Dbar := Submodule.euclideanDual Cbar
    Module.finrank (ZMod 2) Cbar = n - 2 * s ∧
      (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist = 4 ∧
      IsDistanceOptimal Cbar ∧
      Module.finrank (ZMod 2) Dbar = 2 * s + 1 ∧
      (Dbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist =
        (if Even s then n + 1 - typeThreeDualWt1 s else typeThreeDualWt1 s) ∧
      ∀ w : ℕ,
        (Dbar : Set (Option (Fin n) → ZMod 2)).weightDistribution w =
          if w = 0 then 1
          else if w = typeThreeDualWt1 s then n
          else if w = typeThreeDualWt2 s then 2 * n
          else if w = n + 1 - typeThreeDualWt1 s then n
          else if w = n + 1 - typeThreeDualWt2 s then 2 * n
          else if w = n + 1 then 1
          else 0 := by
  dsimp only
  set n := (4 ^ s - 1) / 3
  have hn_pos : 0 < n := typeThree_n_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  set C := Coding.bchCode (ZMod 2) n β 3 1
  set Cbar := parityExtension C
  set Dbar := Submodule.euclideanDual Cbar
  obtain ⟨hC_dim, hC_dist, _, _, hD_wt⟩ := thm_five1_of_three_le hs hcard hβ
  have h2s_lt_n : 2 * s < n := typeThree_two_mul_lt_n hs
  have hCbar_dim : Module.finrank (ZMod 2) Cbar = n - 2 * s := by
    rw [finrank_parityExtension, hC_dim]
  have hCbar_dist : (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist = 4 := by
    rw [hammingMinDist_parityExtension_eq_add_one_of_odd (by rw [hC_dist]; decide), hC_dist]
  have h3n := three_mul_typeThree_n s
  have h4eq : 4 ^ s = 2 ^ (2 * s) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h4s : 64 ≤ 4 ^ s := le_trans (by decide : 64 ≤ 4 ^ 3) (Nat.pow_le_pow_right (by decide) hs)
  have hsp : Fintype.card (ZMod 2) ^
      (Fintype.card (Option (Fin n)) - Module.finrank (ZMod 2) Cbar) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Option (Fin n))) 2 := by
    rw [ZMod.card, Fintype.card_option, Fintype.card_fin, hCbar_dim,
      show n + 1 - (n - 2 * s) = 2 * s + 1 by omega, hammingBallVolume_two_two,
      Nat.add_sub_cancel]
    have hd2 : 2 ∣ (n + 1) * n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]; exact ⟨(2 * k + 1) * k, by ring⟩
      · rw [hk]; exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    obtain ⟨q, hq⟩ := hd2
    have h2q : 2 * (1 + (n + 1) + q) = n ^ 2 + 3 * n + 4 := by linarith
    have h2pow : 2 * 2 ^ (2 * s + 1) = 12 * n + 4 := by
      rw [pow_succ, ← h4eq]; omega
    have hnpos9 : 9 < n := by omega
    have hn_sq : 9 * n < n ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_right hnpos9 hn_pos
    omega
  have hopt : IsDistanceOptimal Cbar :=
    (isDistanceOptimal_of_sphere_packing_bound Cbar 2 (by omega) hsp).2
  have hdual_dim : Module.finrank (ZMod 2) Dbar = 2 * s + 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual Cbar
    rw [hCbar_dim, Fintype.card_option, Fintype.card_fin] at hsum
    change (n - 2 * s) + Module.finrank (ZMod 2) Dbar = n + 1 at hsum
    omega
  let w1 := typeThreeDualWt1 s
  let w2 := typeThreeDualWt2 s
  obtain ⟨heven1, heven2⟩ := even_typeThreeDualWt (by omega : 2 ≤ s)
  have heven : BinaryCode.IsEven (Submodule.euclideanDual C) := by
    rw [BinaryCode.isEven_iff]
    intro x hx
    by_contra hodd
    have hne : (Submodule.euclideanDual C : Set (Fin n → ZMod 2)).weightDistribution
        (hammingNorm x) ≠ 0 :=
      (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨x, hx, rfl⟩
    rw [hD_wt (hammingNorm x)] at hne
    by_cases h0 : hammingNorm x = 0
    · exact hodd (h0 ▸ Even.zero)
    · by_cases h1 : hammingNorm x = w1
      · exact hodd (h1 ▸ heven1)
      · by_cases h2 : hammingNorm x = w2
        · exact hodd (h2 ▸ heven2)
        · simp only [w1, w2] at h1 h2
          simp [h0, h1, h2] at hne
  obtain ⟨hw1_pos, hw2_pos, hw1_ne, hw1_lt, hw2_lt, h11, h12, h21, h22⟩ :=
    typeThree_ext_weight_bounds hs
  have hdual_wt : ∀ w : ℕ,
      (Dbar : Set (Option (Fin n) → ZMod 2)).weightDistribution w =
        if w = 0 then 1
        else if w = w1 then n
        else if w = w2 then 2 * n
        else if w = n + 1 - w1 then n
        else if w = n + 1 - w2 then 2 * n
        else if w = n + 1 then 1
        else 0 := by
    intro w
    rw [weightDistribution_euclideanDual_parityExtension_of_isEven heven w, Fintype.card_fin]
    by_cases hw : w ≤ n + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, hD_wt w, hD_wt (n + 1 - w)]
      exact thm_five2_dual_wt_arith hw1_pos hw2_pos hw1_ne hw1_lt hw2_lt h11 h12 h21 h22 w hw
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      symm
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
  let dD := if Even s then n + 1 - w1 else w1
  have hdD_bounds : 0 < dD ∧ dD ≤ w1 ∧ dD ≤ w2 ∧ dD ≤ n + 1 - w1 ∧
      dD ≤ n + 1 - w2 ∧ dD ≤ n + 1 := by
    have h1 := three_mul_typeThreeDualWt1 (by omega : 2 ≤ s)
    have h2 := three_mul_typeThreeDualWt2 (by omega : 2 ≤ s)
    have h2s1 : 2 * 2 ^ (2 * s - 1) = 2 ^ (2 * s) := by
      rw [← pow_succ', show 2 * s - 1 + 1 = 2 * s by omega]
    have hs1 : 2 * 2 ^ (s - 1) = 2 ^ s := by
      rw [← pow_succ', show s - 1 + 1 = s by omega]
    have h2s : 8 ≤ 2 ^ s := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hs)
    have h4s1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
    have hle1 : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle2 : 2 ^ (s - 1) ≤ 2 ^ (2 * s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [dD]
    by_cases he : Even s <;> simp only [he, ↓reduceIte] at h1 h2 ⊢ <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hdual_d : (Dbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist = dD := by
    obtain ⟨hdD_pos, hdD_w1, hdD_w2, hdD_u1, hdD_u2, hdD_n1⟩ := hdD_bounds
    refine hammingMinDist_eq_of_weightDistribution hdD_pos (fun w hw0 hlt ↦ ?_) ?_
    · rw [hdual_wt w,
        ite_eq_right_iff.mpr fun h ↦ absurd h hw0.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hlt hdD_w1).ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hlt hdD_w2).ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hlt hdD_u1).ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hlt hdD_u2).ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hlt hdD_n1).ne]
    · dsimp only [dD]
      by_cases he : Even s
      · simp only [he, ↓reduceIte]
        rw [hdual_wt (n + 1 - w1),
          ite_eq_right_iff.mpr fun (h : n + 1 - w1 = 0) ↦ False.elim (by omega),
          ite_eq_right_iff.mpr fun (h : n + 1 - w1 = w1) ↦ False.elim (h11 h.symm),
          ite_eq_right_iff.mpr fun (h : n + 1 - w1 = w2) ↦ False.elim (h21 h.symm),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact hn_pos
      · simp only [he, ↓reduceIte]
        rw [hdual_wt w1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hw1_pos.ne',
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact hn_pos
  exact ⟨hCbar_dim, hCbar_dist, hopt, hdual_dim, hdual_d, hdual_wt⟩

/-- **Theorem 6.5 (`thm-five2`)**: for `s ≥ 4`, `n = (4^s - 1) / 3`, and a primitive `n`-th root
of unity `β ∈ K` (`|K| = 2^{2s}`), `\overline{C_{(2, n, 3, 1)}}` has parameters `[n + 1, n - 2s, 4]`
and is distance-optimal with respect to the sphere packing bound, while its dual has parameters
`[n + 1, 2s + 1, d^\perp]` and five-weight distribution. -/
theorem thm_five2 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {s : ℕ} (hs : 4 ≤ s)
    (hcard : Fintype.card K = 2 ^ (2 * s))
    {β : K} (hβ : IsPrimitiveRoot β ((4 ^ s - 1) / 3)) :
    let n := (4 ^ s - 1) / 3
    let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
    let Cbar := parityExtension (Coding.bchCode (ZMod 2) n β 3 1)
    let Dbar := Submodule.euclideanDual Cbar
    Module.finrank (ZMod 2) Cbar = n - 2 * s ∧
      (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist = 4 ∧
      IsDistanceOptimal Cbar ∧
      Module.finrank (ZMod 2) Dbar = 2 * s + 1 ∧
      (Dbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist =
        (if Even s then n + 1 - typeThreeDualWt1 s else typeThreeDualWt1 s) ∧
      ∀ w : ℕ,
        (Dbar : Set (Option (Fin n) → ZMod 2)).weightDistribution w =
          if w = 0 then 1
          else if w = typeThreeDualWt1 s then n
          else if w = typeThreeDualWt2 s then 2 * n
          else if w = n + 1 - typeThreeDualWt1 s then n
          else if w = n + 1 - typeThreeDualWt2 s then 2 * n
          else if w = n + 1 then 1
          else 0 :=
  thm_five2_of_three_le (by omega) hcard hβ

/-- **Example 6.6 (`s = 3`)**: `\overline{C_{(2, 21, 3, 1)}}` has parameters `[22, 15, 4]` and is
distance-optimal, while its dual has parameters `[22, 7, 8]` and weight enumerator
`1 + 21z^8 + 42z^{10} + 42z^{12} + 21z^{14} + z^{22}`. -/
theorem ex_typeThree_ext_s3 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = 2 ^ 6) {β : K} (hβ : IsPrimitiveRoot β 21) :
    let Cbar := parityExtension (Coding.bchCode (ZMod 2) 21 β 3 1)
    let Dbar := Submodule.euclideanDual Cbar
    Module.finrank (ZMod 2) Cbar = 15 ∧
      (Cbar : Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 4 ∧
      IsDistanceOptimal Cbar ∧
      Module.finrank (ZMod 2) Dbar = 7 ∧
      (Dbar : Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 8 ∧
      ∀ w : ℕ,
        (Dbar : Set (Option (Fin 21) → ZMod 2)).weightDistribution w =
          if w = 0 then 1 else if w = 8 then 21 else if w = 10 then 42
          else if w = 12 then 42 else if w = 14 then 21 else if w = 22 then 1 else 0 := by
  have hodd3 : ¬ Even 3 := by decide
  have hw1 : typeThreeDualWt1 3 = 8 := by rw [typeThreeDualWt1_def]; simp [hodd3]
  have hw2 : typeThreeDualWt2 3 = 12 := by rw [typeThreeDualWt2_def]; simp [hodd3]
  have hmain := thm_five2_of_three_le (K := K) (s := 3) (by decide) hcard hβ
  dsimp only at hmain
  simp only [hodd3, ↓reduceIte, hw1, hw2] at hmain
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    fun w ↦ (hmain.2.2.2.2.2 w).trans ?_⟩
  by_cases h0 : w = 0
  · subst h0; decide
  · by_cases h8 : w = 8
    · subst h8; decide
    · by_cases h10 : w = 10
      · subst h10; decide
      · by_cases h12 : w = 12
        · subst h12; decide
        · by_cases h14 : w = 14
          · subst h14; decide
          · by_cases h22 : w = 22
            · subst h22; decide
            · simp [h0, h8, h10, h12, h14, h22]

/-- Concrete `GaloisField 2 6` witness for Example 6.6 (`s = 3`). -/
theorem exists_ex_typeThree_ext_s3_galoisField :
    ∃ β : GaloisField 2 6, IsPrimitiveRoot β 21 ∧
      let Cbar := parityExtension (Coding.bchCode (ZMod 2) 21 β 3 1)
      let Dbar := Submodule.euclideanDual Cbar
      Module.finrank (ZMod 2) Cbar = 15 ∧
        (Cbar : Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 4 ∧
        IsDistanceOptimal Cbar ∧
        Module.finrank (ZMod 2) Dbar = 7 ∧
        (Dbar : Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 8 ∧
        ∀ w : ℕ,
          (Dbar : Set (Option (Fin 21) → ZMod 2)).weightDistribution w =
            if w = 0 then 1 else if w = 8 then 21 else if w = 10 then 42
            else if w = 12 then 42 else if w = 14 then 21 else if w = 22 then 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 6) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 6) = 2 ^ 6 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 6 (by decide)
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeThree_galoisField (s := 3) (by decide)
  rw [show (4 ^ 3 - 1) / 3 = 21 by decide] at hβ
  exact ⟨β, hβ, ex_typeThree_ext_s3 hcard hβ⟩

/-- **Example 6.7 (`s = 4`)**: `\overline{C_{(2, 85, 3, 1)}}` has parameters `[86, 77, 4]` and is
distance-optimal, while its dual has parameters `[86, 9, 38]` and weight enumerator
`1 + 85z^{38} + 170z^{40} + 170z^{46} + 85z^{48} + z^{86}`. -/
theorem ex_typeThree_ext_s4 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = 2 ^ 8) {β : K} (hβ : IsPrimitiveRoot β 85) :
    let Cbar := parityExtension (Coding.bchCode (ZMod 2) 85 β 3 1)
    let Dbar := Submodule.euclideanDual Cbar
    Module.finrank (ZMod 2) Cbar = 77 ∧
      (Cbar : Set (Option (Fin 85) → ZMod 2)).hammingMinDist = 4 ∧
      IsDistanceOptimal Cbar ∧
      Module.finrank (ZMod 2) Dbar = 9 ∧
      (Dbar : Set (Option (Fin 85) → ZMod 2)).hammingMinDist = 38 ∧
      ∀ w : ℕ,
        (Dbar : Set (Option (Fin 85) → ZMod 2)).weightDistribution w =
          if w = 0 then 1 else if w = 38 then 85 else if w = 40 then 170
          else if w = 46 then 170 else if w = 48 then 85 else if w = 86 then 1 else 0 := by
  have heven4 : Even 4 := by decide
  have hw1 : typeThreeDualWt1 4 = 48 := by rw [typeThreeDualWt1_def]; simp [heven4]
  have hw2 : typeThreeDualWt2 4 = 40 := by rw [typeThreeDualWt2_def]; simp [heven4]
  have hmain := thm_five2 (K := K) (s := 4) le_rfl hcard hβ
  dsimp only at hmain
  simp only [heven4, ↓reduceIte, hw1, hw2] at hmain
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    fun w ↦ (hmain.2.2.2.2.2 w).trans ?_⟩
  by_cases h0 : w = 0
  · subst h0; decide
  · by_cases h38 : w = 38
    · subst h38; decide
    · by_cases h40 : w = 40
      · subst h40; decide
      · by_cases h46 : w = 46
        · subst h46; decide
        · by_cases h48 : w = 48
          · subst h48; decide
          · by_cases h86 : w = 86
            · subst h86; decide
            · simp [h0, h38, h40, h46, h48, h86]

/-- Concrete `GaloisField 2 8` witness for Example 6.7 (`s = 4`). -/
theorem exists_ex_typeThree_ext_s4_galoisField :
    ∃ β : GaloisField 2 8, IsPrimitiveRoot β 85 ∧
      let Cbar := parityExtension (Coding.bchCode (ZMod 2) 85 β 3 1)
      let Dbar := Submodule.euclideanDual Cbar
      Module.finrank (ZMod 2) Cbar = 77 ∧
        (Cbar : Set (Option (Fin 85) → ZMod 2)).hammingMinDist = 4 ∧
        IsDistanceOptimal Cbar ∧
        Module.finrank (ZMod 2) Dbar = 9 ∧
        (Dbar : Set (Option (Fin 85) → ZMod 2)).hammingMinDist = 38 ∧
        ∀ w : ℕ,
          (Dbar : Set (Option (Fin 85) → ZMod 2)).weightDistribution w =
            if w = 0 then 1 else if w = 38 then 85 else if w = 40 then 170
            else if w = 46 then 170 else if w = 48 then 85 else if w = 86 then 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 8) = 2 ^ 8 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 8 (by decide)
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeThree_galoisField (s := 4) (by decide)
  rw [show (4 ^ 4 - 1) / 3 = 85 by decide] at hβ
  exact ⟨β, hβ, ex_typeThree_ext_s4 hcard hβ⟩

end TypeThreeExtendedThreeOne

/-! ### 4. The codes `C_{(2, n, 5, 1)}`, Conjecture 6.9, Remark 6.10, Examples 6.11–6.12, and
Open Problem 8.4 -/

section TypeThreeFiveOne

private lemma finrank_bchCode_typeThree_five_one {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {s : ℕ} (hs : 4 ≤ s) {β : K}
    (hβ : IsPrimitiveRoot β ((4 ^ s - 1) / 3)) :
    let n := (4 ^ s - 1) / 3
    let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) n β 5 1) = n - 4 * s := by
  dsimp only
  set n := (4 ^ s - 1) / 3
  obtain ⟨hn_pos, hne13, hdisj13, hc1, hc3⟩ := typeThree_one_three_cosets hs
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hfin := finrank_bchCode_of_coset_reps (F := ZMod 2) hβ (δ := 5) (b := 1)
    (T := ({1, 3} : Finset (ZMod n)))
    (fun j hj ↦ by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · exact ⟨1, by simp, by rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset n 2 1⟩
      · exact ⟨1, by simp, ZMod.mem_cyclotomicCoset.mpr ⟨1, by simp⟩⟩
      · exact ⟨3, by simp, by rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset n 2 3⟩
      · exact ⟨1, by simp, ZMod.mem_cyclotomicCoset.mpr ⟨2, by norm_num⟩⟩)
    (fun γ hγ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
      rcases hγ with rfl | rfl
      · exact ⟨0, by decide, by rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset n 2 1⟩
      · exact ⟨2, by decide, by rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset n 2 3⟩)
    (by
      intro x hx y hy hxy
      rw [ZMod.card 2]
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hdisj13
      · exact hdisj13.symm
      · exact absurd rfl hxy)
  rw [ZMod.card 2, Finset.sum_pair hne13, hc1, hc3] at hfin
  exact hfin.trans (by omega)

/-- **Remark 6.10 (Section 6)**: if `s ≥ 2` is even, then `5 ∣ (4^s - 1) / 3` and
`d(C_{(2, n, 5, 1)}) = 5` by the Li–Li–Ding theorem (`thm_lld`). -/
theorem rem_typeThree_five_one {K : Type*} [Field K] [Algebra (ZMod 2) K] {s : ℕ} (hs : 2 ≤ s)
    (heven : Even s) {β : K} (hβ : IsPrimitiveRoot β ((4 ^ s - 1) / 3)) :
    let n := (4 ^ s - 1) / 3
    let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
    5 ∣ n ∧
    (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5 := by
  dsimp only
  set n := (4 ^ s - 1) / 3
  have hn_pos : 0 < n := typeThree_n_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hdvd15 : 15 ∣ 4 ^ s - 1 := by
    obtain ⟨k, rfl⟩ := heven
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow (k + k) 4 (by decide)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, show k + k = 2 * k by omega, pow_mul,
      show (4 : ZMod 15) ^ 2 = 1 by decide, one_pow, sub_self]
  have hdvd : 5 ∣ n := by
    obtain ⟨q, hq⟩ := hdvd15
    refine ⟨q, ?_⟩
    have h3n := three_mul_typeThree_n s
    omega
  exact ⟨hdvd, thm_lld (F := ZMod 2) hβ (by decide) hdvd (by decide)⟩

/-- **Theorem 6.8 (`thm-s61`)**: for `s ≥ 4` and `n = (4^s - 1) / 3`, `C_{(2, n, 5, 1)}` has
parameters `[n, n - 4s, 5 ≤ d ≤ 6]`, and its extended code `\overline{C_{(2, n, 5, 1)}}` has
parameters `[n + 1, n - 4s, 6]` and is distance-optimal with respect to the sphere packing bound
for `s ≥ 5`. -/
theorem thm_s61 {K : Type*} [Field K] [Algebra (ZMod 2) K] {s : ℕ} (hs : 4 ≤ s)
    {β : K} (hβ : IsPrimitiveRoot β ((4 ^ s - 1) / 3)) :
    let n := (4 ^ s - 1) / 3
    let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
    let C := Coding.bchCode (ZMod 2) n β 5 1
    let Cbar := parityExtension C
    Module.finrank (ZMod 2) C = n - 4 * s ∧
      5 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist ∧
      (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ 6 ∧
      Module.finrank (ZMod 2) Cbar = n - 4 * s ∧
      (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist = 6 ∧
      (5 ≤ s → IsDistanceOptimal Cbar) := by
  dsimp only
  set n := (4 ^ s - 1) / 3
  have hn_pos : 0 < n := typeThree_n_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  set C := Coding.bchCode (ZMod 2) n β 5 1
  set Cbar := parityExtension C
  have hdim : Module.finrank (ZMod 2) C = n - 4 * s := finrank_bchCode_typeThree_five_one hs hβ
  have h4s_lt_n : 4 * s < n := typeThree_four_mul_lt_n (by omega)
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hd_ge : 5 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist :=
    Coding.bch_le_hammingMinDist_bchCode (ZMod 2) hβ hC_ne
  have h3n := three_mul_typeThree_n s
  have h4eq : 4 ^ s = 2 ^ (2 * s) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h4s1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
  have h4s_eq : 4 ^ s = 3 * n + 1 := by omega
  have h85 : 85 ≤ n := by
    have : 256 ≤ 4 ^ s := le_trans (by decide : 256 ≤ 4 ^ 4) (Nat.pow_le_pow_right (by decide) hs)
    omega
  have h2_4s : 2 ^ (4 * s) = (3 * n + 1) ^ 2 := by
    rw [show 4 * s = (2 * s) * 2 by ring, pow_mul, ← h4eq, h4s_eq]
  have hsp_C : Fintype.card (ZMod 2) ^ (Fintype.card (Fin n) - Module.finrank (ZMod 2) C) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin n)) 3 := by
    rw [ZMod.card, Fintype.card_fin, hdim, show n - (n - 4 * s) = 4 * s by omega]
    have h6_pos : (0 : ℤ) < 6 * (hammingBallVolume 2 n 3 : ℤ) - 6 * ((2 ^ (4 * s) : ℕ) : ℤ) := by
      have hv6 : (6 : ℤ) * (hammingBallVolume 2 n 3 : ℤ) =
          6 + 6 * (n : ℤ) + 3 * (n : ℤ) * ((n : ℤ) - 1) +
            (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
        have := congrArg (Nat.cast (R := ℤ)) (six_mul_hammingBallVolume_two_three n)
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega] at this ⊢
        exact this
      have h4s_z : ((2 ^ (4 * s) : ℕ) : ℤ) = (3 * (n : ℤ) + 1) ^ 2 := by exact_mod_cast h2_4s
      rw [hv6, h4s_z]
      have hfac : 6 + 6 * (n : ℤ) + 3 * (n : ℤ) * ((n : ℤ) - 1) +
          (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) - 6 * (3 * (n : ℤ) + 1) ^ 2 =
          (n : ℤ) * ((n : ℤ) * ((n : ℤ) - 54) - 31) := by ring
      rw [hfac]
      have hnz : (85 : ℤ) ≤ (n : ℤ) := by exact_mod_cast h85
      nlinarith
    exact Int.ofNat_lt.mp (by linarith)
  have hd_le : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ 6 :=
    hammingMinDist_le_two_mul_of_lt_hammingBallVolume C 3 hsp_C
  have hCbar_dim : Module.finrank (ZMod 2) Cbar = n - 4 * s := by
    rw [finrank_parityExtension, hdim]
  have hCbar_ge : 6 ≤ (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist :=
    two_mul_le_hammingMinDist_parityExtension hC_ne (t := 3) (by decide) (by omega)
  have hsp_Cbar_of : ∀ hs5 : 5 ≤ s, Fintype.card (ZMod 2) ^
      (Fintype.card (Option (Fin n)) - Module.finrank (ZMod 2) Cbar) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Option (Fin n))) 3 := by
    intro hs5
    have h341 : 341 ≤ n := by
      have : 1024 ≤ 4 ^ s :=
        le_trans (by decide : 1024 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by decide) hs5)
      omega
    rw [ZMod.card, Fintype.card_option, Fintype.card_fin, hCbar_dim,
      show n + 1 - (n - 4 * s) = 4 * s + 1 by omega]
    have h6_pos : (0 : ℤ) < 6 * (hammingBallVolume 2 (n + 1) 3 : ℤ) -
        6 * ((2 ^ (4 * s + 1) : ℕ) : ℤ) := by
      have hv6 : (6 : ℤ) * (hammingBallVolume 2 (n + 1) 3 : ℤ) =
          6 + 6 * ((n + 1 : ℕ) : ℤ) + 3 * ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) +
            ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) * (((n + 1 : ℕ) : ℤ) - 2) := by
        have := congrArg (Nat.cast (R := ℤ)) (six_mul_hammingBallVolume_two_three (n + 1))
        zify [show 1 ≤ n + 1 by omega, show 2 ≤ n + 1 by omega] at this ⊢
        exact this
      have h4s1_z : ((2 ^ (4 * s + 1) : ℕ) : ℤ) = 2 * (3 * (n : ℤ) + 1) ^ 2 := by
        rw [pow_succ, h2_4s]; push_cast; ring
      rw [hv6, h4s1_z]
      have hfac : 6 + 6 * ((n + 1 : ℕ) : ℤ) + 3 * ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) +
          ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) * (((n + 1 : ℕ) : ℤ) - 2) -
          6 * (2 * (3 * (n : ℤ) + 1) ^ 2) =
          (n : ℤ) * ((n : ℤ) * ((n : ℤ) - 105) - 64) := by push_cast; ring
      rw [hfac]
      have hnz : (341 : ℤ) ≤ (n : ℤ) := by exact_mod_cast h341
      nlinarith
    exact Int.ofNat_lt.mp (by linarith)
  have hCbar_dist : (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist = 6 := by
    by_cases hs5 : 5 ≤ s
    · exact (isDistanceOptimal_of_sphere_packing_bound Cbar 3 hCbar_ge (hsp_Cbar_of hs5)).1
    · have hs4 : s = 4 := by omega
      have heven_s : Even s := hs4 ▸ (by decide : Even 4)
      have hd5 : (C : Set (Fin n → ZMod 2)).hammingMinDist = 5 := by
        have hrem := rem_typeThree_five_one (by omega) heven_s hβ
        exact hrem.2
      rw [hammingMinDist_parityExtension_eq_add_one_of_odd (by rw [hd5]; decide), hd5]
  refine ⟨hdim, hd_ge, hd_le, hCbar_dim, hCbar_dist, fun hs5 ↦ ?_⟩
  exact (isDistanceOptimal_of_sphere_packing_bound Cbar 3 hCbar_ge (hsp_Cbar_of hs5)).2

/-- **Conjecture 6.9 (Section 6)**: for every `s ≥ 2`, `n = (4^s - 1) / 3`, and primitive `n`-th
root of unity `β` in `GF(2^{2s})`, the BCH code `C_{(2, n, 5, 1)}` has minimum Hamming distance
`5`. -/
def ConjTypeThreeFiveOne : Prop :=
  ∀ s : ℕ, ∀ hs : 2 ≤ s, ∀ {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K],
    Fintype.card K = 2 ^ (2 * s) →
    let n := (4 ^ s - 1) / 3
    let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
    ∀ {β : K}, IsPrimitiveRoot β n →
      (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5

/-- Definitional expansion of `ConjTypeThreeFiveOne`. -/
theorem conjTypeThreeFiveOne_def :
    ConjTypeThreeFiveOne =
      (∀ s : ℕ, ∀ hs : 2 ≤ s, ∀ {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K],
        Fintype.card K = 2 ^ (2 * s) →
        let n := (4 ^ s - 1) / 3
        let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
        ∀ {β : K}, IsPrimitiveRoot β n →
          (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5) := by
  rfl

/-- Equivalence characterization of `ConjTypeThreeFiveOne`. -/
theorem conjTypeThreeFiveOne_iff :
    ConjTypeThreeFiveOne ↔
      ∀ s : ℕ, ∀ hs : 2 ≤ s, ∀ {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K],
        Fintype.card K = 2 ^ (2 * s) →
        let n := (4 ^ s - 1) / 3
        let _ : NeZero n := ⟨(typeThree_n_pos (by omega)).ne'⟩
        ∀ {β : K}, IsPrimitiveRoot β n →
          (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5 := by
  rfl

/-- **Example 6.11 (`s = 3`)**: `C_{(2, 21, 5, 1)}` has parameters `[21, 12, 5]` and is
distance-optimal, and its extended code `\overline{C_{(2, 21, 5, 1)}}` has parameters `[22, 12, 6]`
and is distance-optimal. -/
theorem ex_typeThree_five_one_s3 {K : Type*} [Field K] [Algebra (ZMod 2) K] {β : K}
    (hβ : IsPrimitiveRoot β 21) :
    let C := Coding.bchCode (ZMod 2) 21 β 5 1
    let Cbar := parityExtension C
    Module.finrank (ZMod 2) C = 12 ∧
      (C : Set (Fin 21 → ZMod 2)).hammingMinDist = 5 ∧
      IsDistanceOptimal C ∧
      Module.finrank (ZMod 2) Cbar = 12 ∧
      (Cbar : Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 6 ∧
      IsDistanceOptimal Cbar := by
  dsimp only
  set C := Coding.bchCode (ZMod 2) 21 β 5 1
  set Cbar := parityExtension C
  have hord : orderOf ((2 : ℕ) : ZMod 21) = 6 := by
    simpa using orderOf_two_typeThree (s := 3) (by decide)
  have hc1 : ZMod.cyclotomicCoset 21 2 (1 : ZMod 21) = {1, 2, 4, 8, 16, 11} := by
    rw [ZMod.cyclotomicCoset_eq_image_range_orderOf (by decide : Nat.Coprime 2 21), hord]
    decide
  have hc3 : ZMod.cyclotomicCoset 21 2 (3 : ZMod 21) = {3, 6, 12} := by
    rw [ZMod.cyclotomicCoset_eq_image_range_orderOf (by decide : Nat.Coprime 2 21), hord]
    decide
  have hdisj13 : Disjoint (ZMod.cyclotomicCoset 21 2 (1 : ZMod 21))
      (ZMod.cyclotomicCoset 21 2 (3 : ZMod 21)) := by
    rw [hc1, hc3]; decide
  have hdim : Module.finrank (ZMod 2) C = 12 := by
    have hfin := finrank_bchCode_of_coset_reps (F := ZMod 2) hβ (δ := 5) (b := 1)
      (T := ({1, 3} : Finset (ZMod 21)))
      (fun j hj ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
        · exact ⟨1, by simp, by rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset 21 2 1⟩
        · exact ⟨1, by simp, ZMod.mem_cyclotomicCoset.mpr ⟨1, by simp⟩⟩
        · exact ⟨3, by simp, by rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset 21 2 3⟩
        · exact ⟨1, by simp, ZMod.mem_cyclotomicCoset.mpr ⟨2, by norm_num⟩⟩)
      (fun γ hγ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
        rcases hγ with rfl | rfl
        · exact ⟨0, by decide,
            by rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset 21 2 1⟩
        · exact ⟨2, by decide,
            by rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset 21 2 3⟩)
      (by
        intro x hx y hy hxy
        rw [ZMod.card 2]
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact hdisj13
        · exact hdisj13.symm
        · exact absurd rfl hxy)
    rw [ZMod.card 2, Finset.sum_pair (by decide : (1 : ZMod 21) ≠ 3), hc1, hc3,
      show ({1, 2, 4, 8, 16, 11} : Finset (ZMod 21)).card = 6 by decide,
      show ({3, 6, 12} : Finset (ZMod 21)).card = 3 by decide] at hfin
    simpa using hfin
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hd_ge : 5 ≤ (C : Set (Fin 21 → ZMod 2)).hammingMinDist :=
    Coding.bch_le_hammingMinDist_bchCode (ZMod 2) hβ hC_ne
  have hd_le : (C : Set (Fin 21 → ZMod 2)).hammingMinDist ≤ 5 := by
    by_contra hgt
    push Not at hgt
    exact not_exists_binaryLinearCode_21_12_six ⟨C, hdim, Nat.succ_le_of_lt hgt⟩
  have hd_eq : (C : Set (Fin 21 → ZMod 2)).hammingMinDist = 5 := le_antisymm hd_le hd_ge
  have hopt_C : IsDistanceOptimal C :=
    isDistanceOptimal_of_21_12_5 C (Fintype.card_fin 21) hdim hd_eq
  have hCbar_dim : Module.finrank (ZMod 2) Cbar = 12 := by
    rw [finrank_parityExtension, hdim]
  have hCbar_dist : (Cbar : Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 6 := by
    rw [hammingMinDist_parityExtension_eq_add_one_of_odd (by rw [hd_eq]; decide), hd_eq]
  have hsp_Cbar : Fintype.card (ZMod 2) ^
      (Fintype.card (Option (Fin 21)) - Module.finrank (ZMod 2) Cbar) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Option (Fin 21))) 3 := by
    rw [ZMod.card, Fintype.card_option, Fintype.card_fin, hCbar_dim, hammingBallVolume_two_three]
    decide
  have hopt_Cbar : IsDistanceOptimal Cbar :=
    (isDistanceOptimal_of_sphere_packing_bound Cbar 3 (by omega) hsp_Cbar).2
  exact ⟨hdim, hd_eq, hopt_C, hCbar_dim, hCbar_dist, hopt_Cbar⟩

/-- Concrete `GaloisField 2 6` witness for Example 6.11 (`s = 3`, `[21, 12, 5]` / `[22, 12, 6]`). -/
theorem exists_ex_typeThree_five_one_s3_galoisField :
    ∃ β : GaloisField 2 6, IsPrimitiveRoot β 21 ∧
      let C := Coding.bchCode (ZMod 2) 21 β 5 1
      let Cbar := parityExtension C
      Module.finrank (ZMod 2) C = 12 ∧
        (C : Set (Fin 21 → ZMod 2)).hammingMinDist = 5 ∧
        IsDistanceOptimal C ∧
        Module.finrank (ZMod 2) Cbar = 12 ∧
        (Cbar : Set (Option (Fin 21) → ZMod 2)).hammingMinDist = 6 ∧
        IsDistanceOptimal Cbar := by
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeThree_galoisField (s := 3) (by decide)
  rw [show (4 ^ 3 - 1) / 3 = 21 by decide] at hβ
  exact ⟨β, hβ, ex_typeThree_five_one_s3 hβ⟩

/-- Counterexample witness for the Section 9 summary dimension slip (`binoptcode-10.25.tex:1238`,
`arXiv:2510.22259v1`) at `s = 3`: `\overline{C_{(2, 21, 5, 1)}}` has dimension `12 ≠ 21 - 4 * 3`. -/
theorem typeThree_five_one_s3_dim_ne :
    ∃ β : GaloisField 2 6, IsPrimitiveRoot β 21 ∧
      Module.finrank (ZMod 2) (parityExtension (Coding.bchCode (ZMod 2) 21 β 5 1)) ≠
        (4 ^ 3 - 1) / 3 - 4 * 3 := by
  obtain ⟨β, hβ, _, _, _, hdim, _, _⟩ := exists_ex_typeThree_five_one_s3_galoisField
  exact ⟨β, hβ, by rw [hdim]; decide⟩

/-- **Example 6.12 (`s = 4`)**: `C_{(2, 85, 5, 1)}` has parameters `[85, 69, 5]`, and its extended
code `\overline{C_{(2, 85, 5, 1)}}` has parameters `[86, 69, 6]`. -/
theorem ex_typeThree_five_one_s4 {K : Type*} [Field K] [Algebra (ZMod 2) K] {β : K}
    (hβ : IsPrimitiveRoot β 85) :
    let C := Coding.bchCode (ZMod 2) 85 β 5 1
    let Cbar := parityExtension C
    Module.finrank (ZMod 2) C = 69 ∧
      (C : Set (Fin 85 → ZMod 2)).hammingMinDist = 5 ∧
      Module.finrank (ZMod 2) Cbar = 69 ∧
      (Cbar : Set (Option (Fin 85) → ZMod 2)).hammingMinDist = 6 := by
  dsimp only
  have hmain := thm_s61 (s := 4) le_rfl hβ
  dsimp only at hmain
  have hd_eq : (Coding.bchCode (ZMod 2) 85 β 5 1 : Set (Fin 85 → ZMod 2)).hammingMinDist = 5 := by
    have hrem := rem_typeThree_five_one (s := 4) (by decide) (by decide) hβ
    exact hrem.2
  exact ⟨hmain.1, hd_eq, hmain.2.2.2.1, hmain.2.2.2.2.1⟩

/-- Concrete `GaloisField 2 8` witness for Example 6.12 (`s = 4`, `[85, 69, 5]` / `[86, 69, 6]`). -/
theorem exists_ex_typeThree_five_one_s4_galoisField :
    ∃ β : GaloisField 2 8, IsPrimitiveRoot β 85 ∧
      let C := Coding.bchCode (ZMod 2) 85 β 5 1
      let Cbar := parityExtension C
      Module.finrank (ZMod 2) C = 69 ∧
        (C : Set (Fin 85 → ZMod 2)).hammingMinDist = 5 ∧
        Module.finrank (ZMod 2) Cbar = 69 ∧
        (Cbar : Set (Option (Fin 85) → ZMod 2)).hammingMinDist = 6 := by
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeThree_galoisField (s := 4) (by decide)
  rw [show (4 ^ 4 - 1) / 3 = 85 by decide] at hβ
  exact ⟨β, hβ, ex_typeThree_five_one_s4 hβ⟩

/-- **Section 8, Open Problem 8.4 (`sec-open`)**: whether there exist parameters `(δ, b)` such
that for infinitely many lengths `n` in one of the three families `(2^{2s} + 1)(2^s - 1)`,
`2^{2s} + 2^s + 1`, or `(2^s - 1) / lam` (with `lam > 1` a constant divisor of `2^s - 1` and
`lam < 2^s - 1`), the binary BCH code `C_{(2, n, δ, b)}` (`2 ≤ δ ≤ n`) satisfies
`dim(C) ≥ (n - 1) / 2` and `d(C) ≥ √n / 2` (equivalently `4 * d(C)^2 ≥ n`). -/
def OpenProblemFour : Prop :=
  ∃ (δ : ℕ → ℕ) (b : ℕ → ℤ),
    (∀ M : ℕ, ∃ s : ℕ, M ≤ s ∧ ∃ hs : 1 ≤ s,
      let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
      let _ : NeZero n := ⟨(typeOne_n_pos hs).ne'⟩
      2 ≤ δ s ∧ δ s ≤ n ∧
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K) (β : K),
        IsPrimitiveRoot β n ∧
        let C := Coding.bchCode (ZMod 2) n β (δ s) (b s)
        (n - 1) / 2 ≤ Module.finrank (ZMod 2) C ∧
        n ≤ 4 * (C : Set (Fin n → ZMod 2)).hammingMinDist ^ 2) ∨
    (∀ M : ℕ, ∃ s : ℕ, M ≤ s ∧ 1 ≤ s ∧
      let n := 2 ^ (2 * s) + 2 ^ s + 1
      2 ≤ δ s ∧ δ s ≤ n ∧
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K) (β : K),
        IsPrimitiveRoot β n ∧
        let C := Coding.bchCode (ZMod 2) n β (δ s) (b s)
        (n - 1) / 2 ≤ Module.finrank (ZMod 2) C ∧
        n ≤ 4 * (C : Set (Fin n → ZMod 2)).hammingMinDist ^ 2) ∨
    (∃ (lam : ℕ) (hlam : 1 < lam),
      ∀ M : ℕ, ∃ s : ℕ, M ≤ s ∧ 1 ≤ s ∧ lam ∣ 2 ^ s - 1 ∧ ∃ hlt : lam < 2 ^ s - 1,
        let n := (2 ^ s - 1) / lam
        let _ : NeZero n := ⟨(Nat.div_pos hlt.le (by omega)).ne'⟩
        2 ≤ δ s ∧ δ s ≤ n ∧
        ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K) (β : K),
          IsPrimitiveRoot β n ∧
          let C := Coding.bchCode (ZMod 2) n β (δ s) (b s)
          (n - 1) / 2 ≤ Module.finrank (ZMod 2) C ∧
          n ≤ 4 * (C : Set (Fin n → ZMod 2)).hammingMinDist ^ 2)

/-- Definitional expansion of `OpenProblemFour`. -/
theorem openProblemFour_def :
    OpenProblemFour =
      (∃ (δ : ℕ → ℕ) (b : ℕ → ℤ),
        (∀ M : ℕ, ∃ s : ℕ, M ≤ s ∧ ∃ hs : 1 ≤ s,
          let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
          let _ : NeZero n := ⟨(typeOne_n_pos hs).ne'⟩
          2 ≤ δ s ∧ δ s ≤ n ∧
          ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K) (β : K),
            IsPrimitiveRoot β n ∧
            let C := Coding.bchCode (ZMod 2) n β (δ s) (b s)
            (n - 1) / 2 ≤ Module.finrank (ZMod 2) C ∧
            n ≤ 4 * (C : Set (Fin n → ZMod 2)).hammingMinDist ^ 2) ∨
        (∀ M : ℕ, ∃ s : ℕ, M ≤ s ∧ 1 ≤ s ∧
          let n := 2 ^ (2 * s) + 2 ^ s + 1
          2 ≤ δ s ∧ δ s ≤ n ∧
          ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K) (β : K),
            IsPrimitiveRoot β n ∧
            let C := Coding.bchCode (ZMod 2) n β (δ s) (b s)
            (n - 1) / 2 ≤ Module.finrank (ZMod 2) C ∧
            n ≤ 4 * (C : Set (Fin n → ZMod 2)).hammingMinDist ^ 2) ∨
        (∃ (lam : ℕ) (hlam : 1 < lam),
          ∀ M : ℕ, ∃ s : ℕ, M ≤ s ∧ 1 ≤ s ∧ lam ∣ 2 ^ s - 1 ∧ ∃ hlt : lam < 2 ^ s - 1,
            let n := (2 ^ s - 1) / lam
            let _ : NeZero n := ⟨(Nat.div_pos hlt.le (by omega)).ne'⟩
            2 ≤ δ s ∧ δ s ≤ n ∧
            ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K) (β : K),
              IsPrimitiveRoot β n ∧
              let C := Coding.bchCode (ZMod 2) n β (δ s) (b s)
              (n - 1) / 2 ≤ Module.finrank (ZMod 2) C ∧
              n ≤ 4 * (C : Set (Fin n → ZMod 2)).hammingMinDist ^ 2)) := by
  rfl

/-- Equivalence characterization of `OpenProblemFour`. -/
theorem openProblemFour_iff :
    OpenProblemFour ↔
      ∃ (δ : ℕ → ℕ) (b : ℕ → ℤ),
        (∀ M : ℕ, ∃ s : ℕ, M ≤ s ∧ ∃ hs : 1 ≤ s,
          let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
          let _ : NeZero n := ⟨(typeOne_n_pos hs).ne'⟩
          2 ≤ δ s ∧ δ s ≤ n ∧
          ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K) (β : K),
            IsPrimitiveRoot β n ∧
            let C := Coding.bchCode (ZMod 2) n β (δ s) (b s)
            (n - 1) / 2 ≤ Module.finrank (ZMod 2) C ∧
            n ≤ 4 * (C : Set (Fin n → ZMod 2)).hammingMinDist ^ 2) ∨
        (∀ M : ℕ, ∃ s : ℕ, M ≤ s ∧ 1 ≤ s ∧
          let n := 2 ^ (2 * s) + 2 ^ s + 1
          2 ≤ δ s ∧ δ s ≤ n ∧
          ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K) (β : K),
            IsPrimitiveRoot β n ∧
            let C := Coding.bchCode (ZMod 2) n β (δ s) (b s)
            (n - 1) / 2 ≤ Module.finrank (ZMod 2) C ∧
            n ≤ 4 * (C : Set (Fin n → ZMod 2)).hammingMinDist ^ 2) ∨
        (∃ (lam : ℕ) (hlam : 1 < lam),
          ∀ M : ℕ, ∃ s : ℕ, M ≤ s ∧ 1 ≤ s ∧ lam ∣ 2 ^ s - 1 ∧ ∃ hlt : lam < 2 ^ s - 1,
            let n := (2 ^ s - 1) / lam
            let _ : NeZero n := ⟨(Nat.div_pos hlt.le (by omega)).ne'⟩
            2 ≤ δ s ∧ δ s ≤ n ∧
            ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K) (β : K),
              IsPrimitiveRoot β n ∧
              let C := Coding.bchCode (ZMod 2) n β (δ s) (b s)
              (n - 1) / 2 ≤ Module.finrank (ZMod 2) C ∧
              n ≤ 4 * (C : Set (Fin n → ZMod 2)).hammingMinDist ^ 2) := by
  rfl

end TypeThreeFiveOne

end Papers.arxiv_2510_22259
