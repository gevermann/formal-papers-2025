module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2510_22259.BchEquiv
public import Papers.arxiv_2510_22259.TypeOneDualWeights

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
# Section 4: The First Type of Binary BCH Codes and Their Related Codes

This module formalizes Section 4 of `arXiv:2510.22259v1` (`n = (2^{2s} + 1)(2^s - 1)`)
unconditionally under standard Lean axioms:

- Primitive `n`-th roots of unity `β = α^{2^s + 1}` in `𝔽_{2^{4s}}` and existence in
  `GaloisField 2 (4 * s)` (`isPrimitiveRoot_typeOne_of_primitive`,
  `exists_isPrimitiveRoot_typeOne_galoisField`).
- Order of `2` modulo `n` and Aly–Klappenecker–Sarvepalli coset leaders (`lem_sec3_of_two_le`,
  `lem_sec3`; Lemma 4.1).
- Parameters and dual weight enumerator of `C_{(2, n, 3, 1)}` (`thm_one1`, Theorem 4.2;
  Examples 4.3–4.4 for `s = 2, 3`).
- Distance-optimality and five-weight dual weight enumerator of `\overline{C_{(2, n, 3, 1)}}`
  (`thm_one2`, Theorem 4.5).
- Distance-optimality of `C_{(2, n, 6, 0)}` (`thm_one2_add`, Theorem 4.6, `s ≥ 8`).
- Bounds on `C_{(2, n, 5, 1)}` and distance-optimality of `\overline{C_{(2, n, 5, 1)}}`
  (`thm_s31`, Theorem 4.7, `s ≥ 4`).
- Conjecture 4.8 (`ConjTypeOneFiveOne`), Remark 4.9 (`rem_typeOne_five_one`), and explicit
  Examples 4.10–4.11 for `s = 2` (`[51, 35, 5]` / `[52, 35, 6]`) and `s = 3`
  (`[455, 431, 5]` / `[456, 431, 6]`).
-/

public section

namespace Papers.arxiv_2510_22259

open Finset Polynomial TauCeti

/-! ### 1. Primitive roots and cyclotomic cosets (`n = (2^{2s} + 1)(2^s - 1)`) -/

section PrimitiveRootsAndCosets

/-- If `α` is a primitive `(2 ^ (4 * s) - 1)`-th root of unity (`s ≥ 1`), then
`α ^ (2 ^ s + 1)` is a primitive `((2 ^ (2 * s) + 1) * (2 ^ s - 1))`-th root of unity. -/
theorem isPrimitiveRoot_typeOne_of_primitive {K : Type*} [CommMonoid K] {s : ℕ} (hs : 1 ≤ s)
    {α : K} (hα : IsPrimitiveRoot α (2 ^ (4 * s) - 1)) :
    IsPrimitiveRoot (α ^ (2 ^ s + 1)) ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) := by
  have hpos : 0 < 2 ^ (4 * s) - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
  have hprod : 2 ^ (4 * s) - 1 = (2 ^ s + 1) * ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) := by
    zify [Nat.one_le_pow (4 * s) 2 (by decide), Nat.one_le_pow s 2 (by decide)]
    rw [show 4 * s = s * 4 by ring, show 2 * s = s * 2 by ring, pow_mul, pow_mul]
    ring
  exact hα.pow hpos hprod

/-- Every finite field of cardinality `2 ^ (4 * s)` (`s ≥ 1`) contains a primitive
`((2 ^ (2 * s) + 1) * (2 ^ s - 1))`-th root of unity. -/
theorem exists_isPrimitiveRoot_typeOne_of_card {K : Type*} [Field K] [Fintype K] {s : ℕ}
    (hs : 1 ≤ s) (hcard : Fintype.card K = 2 ^ (4 * s)) :
    ∃ β : K, IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = 2 ^ (4 * s) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  have hg_prim : IsPrimitiveRoot (g : K) (2 ^ (4 * s) - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (hord ▸ IsPrimitiveRoot.orderOf g)
  exact ⟨(g : K) ^ (2 ^ s + 1), isPrimitiveRoot_typeOne_of_primitive hs hg_prim⟩

/-- For `s ≥ 1`, `GaloisField 2 (4 * s)` contains a primitive
`((2 ^ (2 * s) + 1) * (2 ^ s - 1))`-th root of unity. -/
theorem exists_isPrimitiveRoot_typeOne_galoisField {s : ℕ} (hs : 1 ≤ s) :
    ∃ β : GaloisField 2 (4 * s),
      IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 (4 * s)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 (4 * s)) = 2 ^ (4 * s) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (4 * s) (by omega)
  exact exists_isPrimitiveRoot_typeOne_of_card hs hcard

private lemma two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · decide
    · have : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm)
      rw [pow_succ']
      omega

private lemma typeOne_four_mul_lt_n {s : ℕ} (hs : 2 ≤ s) :
    4 * s < (2 ^ (2 * s) + 1) * (2 ^ s - 1) := by
  have hle : 4 * s ≤ 2 ^ (2 * s) := by
    rw [show 4 * s = 2 * (2 * s) by ring]
    exact two_mul_le_two_pow (2 * s)
  have h2s : 4 ≤ 2 ^ s := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs)
  have hmul : 2 ^ (2 * s) + 1 ≤ (2 ^ (2 * s) + 1) * (2 ^ s - 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

private lemma typeOne_eight_mul_add_one_lt_n {s : ℕ} (hs : 2 ≤ s) :
    8 * s + 1 < (2 ^ (2 * s) + 1) * (2 ^ s - 1) := by
  have hle : 4 * s ≤ 2 ^ (2 * s) := by
    rw [show 4 * s = 2 * (2 * s) by ring]
    exact two_mul_le_two_pow (2 * s)
  have h2s : 4 ≤ 2 ^ s := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs)
  have hmul : (2 ^ (2 * s) + 1) * 3 ≤ (2 ^ (2 * s) + 1) * (2 ^ s - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Cyclotomic coset structure for `n = (2 ^ (2 * s) + 1) * (2 ^ s - 1)` when `2 ≤ s`:
`ord_n(2) = 4 * s`, and every odd `i` with `1 ≤ i ≤ 2 ^ s - 1` is a coset leader with
`|C_i| = 4 * s`. -/
theorem lem_sec3_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    orderOf (2 : ZMod ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) = 4 * s ∧
      ∀ i : ℕ, Odd i → 1 ≤ i → i ≤ 2 ^ s - 1 →
        (i < (2 ^ (2 * s) + 1) * (2 ^ s - 1) ∧
          ZMod.IsCosetLeader ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) 2
            (i : ZMod ((2 ^ (2 * s) + 1) * (2 ^ s - 1)))) ∧
        #(ZMod.cyclotomicCoset ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) 2
          (i : ZMod ((2 ^ (2 * s) + 1) * (2 ^ s - 1)))) = 4 * s := by
  set n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
  have hn_pos : 0 < n := typeOne_n_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hord : orderOf (2 : ZMod n) = 4 * s := orderOf_two_typeOne (by omega)
  refine ⟨hord, fun i hi_odd hi1 hi_le ↦ ?_⟩
  have hu : 4 ≤ 2 ^ s := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs)
  have hm2 : 2 ≤ orderOf (2 : ZMod n) := by rw [hord]; omega
  set u := 2 ^ s
  have h2s : 2 ^ (2 * s) = u ^ 2 := by rw [show 2 * s = s * 2 by ring, pow_mul]
  have h4s : 2 ^ (4 * s) = u ^ 4 := by rw [show 4 * s = s * 4 by ring, pow_mul]
  have hn_lo : 2 ^ (orderOf (2 : ZMod n) / 2) < n := by
    rw [hord, show 4 * s / 2 = 2 * s by omega]
    dsimp only [n]
    rw [h2s]
    have h1u : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    zify [h1u]
    set uz : ℤ := (2 : ℤ) ^ s
    change uz ^ 2 < (uz ^ 2 + 1) * (uz - 1)
    have hdiff : (uz ^ 2 + 1) * (uz - 1) - uz ^ 2 = uz ^ 2 * (uz - 2) + (uz - 1) := by ring
    have huz : (4 : ℤ) ≤ uz :=
      le_trans (by decide) (pow_le_pow_right₀ (by decide) hs)
    have hpos_d : (0 : ℤ) < uz ^ 2 * (uz - 2) + (uz - 1) := by
      have : (0 : ℤ) < uz - 2 := by omega
      have : (0 : ℤ) < uz - 1 := by omega
      positivity
    linarith
  have hn_hi : n ≤ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [hord]
    have hpos : 0 < 2 ^ (4 * s) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
    exact Nat.le_of_dvd hpos typeOne_n_dvd
  have hs_hi : i ≤ n * 2 ^ ((orderOf (2 : ZMod n) + 1) / 2) /
      (2 ^ orderOf (2 : ZMod n) - 1) := by
    rw [hord, show (4 * s + 1) / 2 = 2 * s by omega]
    have hpos : 0 < 2 ^ (4 * s) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
    refine (Nat.le_div_iff_mul_le hpos).mpr ((Nat.mul_le_mul_right _ hi_le).trans ?_)
    dsimp only [n]
    rw [h2s, h4s]
    change (u - 1) * (u ^ 4 - 1) ≤ (u ^ 2 + 1) * (u - 1) * u ^ 2
    have h1u : 1 ≤ u := Nat.one_le_pow s 2 (by decide)
    have h1u4 : 1 ≤ u ^ 4 := Nat.one_le_pow 4 u (by omega)
    zify [h1u, h1u4]
    have hdiff : ((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) * (u : ℤ) ^ 2 -
        ((u : ℤ) - 1) * ((u : ℤ) ^ 4 - 1) = ((u : ℤ) - 1) * ((u : ℤ) ^ 2 + 1) := by ring
    change 4 ≤ u at hu
    have huz : (4 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    have hnn : (0 : ℤ) ≤ ((u : ℤ) - 1) * ((u : ℤ) ^ 2 + 1) := by
      have : (0 : ℤ) ≤ (u : ℤ) - 1 := by omega
      positivity
    linarith
  have haks := lem_aks_of_two_le_orderOf (typeOne_n_odd (by omega)) (by decide) hm2 hn_lo hn_hi
    hi1 hs_hi
  have hnot2 : ¬ 2 ∣ i := by obtain ⟨k, rfl⟩ := hi_odd; omega
  exact ⟨haks.2 hnot2, haks.1.trans hord⟩

/-- **Lemma 4.1 (`arXiv:2510.22259v1`)**: for `s ≥ 3` and `n = (2^{2s} + 1)(2^s - 1)`,
`ord_n(2) = 4s`, and every odd `i` with `1 ≤ i ≤ 2^s - 1` is a coset leader with `|C_i| = 4s`. -/
theorem lem_sec3 {s : ℕ} (hs : 3 ≤ s) :
    orderOf (2 : ZMod ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) = 4 * s ∧
      ∀ i : ℕ, Odd i → 1 ≤ i → i ≤ 2 ^ s - 1 →
        (i < (2 ^ (2 * s) + 1) * (2 ^ s - 1) ∧
          ZMod.IsCosetLeader ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) 2
            (i : ZMod ((2 ^ (2 * s) + 1) * (2 ^ s - 1)))) ∧
        #(ZMod.cyclotomicCoset ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) 2
          (i : ZMod ((2 ^ (2 * s) + 1) * (2 ^ s - 1)))) = 4 * s :=
  lem_sec3_of_two_le (by omega)

private lemma typeOne_pow_rel {s : ℕ} (hs : 2 ≤ s) :
    let v := 2 ^ (s - 1)
    2 ≤ v ∧ 2 ^ s = 2 * v ∧ 2 ^ (2 * s - 1) = 2 * v ^ 2 ∧
      2 ^ (2 * s) = 4 * v ^ 2 ∧ 2 ^ (3 * s - 1) = 4 * v ^ 3 ∧ 2 ^ (4 * s) = 16 * v ^ 4 := by
  intro v
  have hv2 : 2 ≤ v := Nat.le_self_pow (by omega) 2
  have h2s : 2 ^ s = 2 * v := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
  have h2s1 : 2 ^ (2 * s - 1) = 2 * v ^ 2 := by
    conv_lhs =>
      rw [show 2 * s - 1 = 2 * (s - 1) + 1 by omega, pow_succ, mul_comm 2 (s - 1), pow_mul,
        mul_comm]
  have h2s2 : 2 ^ (2 * s) = 4 * v ^ 2 := by
    conv_lhs =>
      rw [show 2 * s = 2 * (s - 1) + 2 by omega, pow_add, mul_comm 2 (s - 1), pow_mul, mul_comm]
    change 2 ^ 2 * v ^ 2 = 4 * v ^ 2
    norm_num
  have h3s1 : 2 ^ (3 * s - 1) = 4 * v ^ 3 := by
    conv_lhs =>
      rw [show 3 * s - 1 = 3 * (s - 1) + 2 by omega, pow_add, mul_comm 3 (s - 1), pow_mul,
        mul_comm]
    change 2 ^ 2 * v ^ 3 = 4 * v ^ 3
    norm_num
  have h4s : 2 ^ (4 * s) = 16 * v ^ 4 := by
    conv_lhs =>
      rw [show 4 * s = 4 * (s - 1) + 4 by omega, pow_add, mul_comm 4 (s - 1), pow_mul, mul_comm]
    change 2 ^ 4 * v ^ 4 = 16 * v ^ 4
    norm_num
  exact ⟨hv2, h2s, h2s1, h2s2, h3s1, h4s⟩

private lemma typeOne_one_three_cosets {s : ℕ} (hs : 2 ≤ s) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    0 < n ∧ (1 : ZMod n) ≠ 3 ∧
      Disjoint (ZMod.cyclotomicCoset n 2 (1 : ZMod n))
        (ZMod.cyclotomicCoset n 2 (3 : ZMod n)) ∧
      #(ZMod.cyclotomicCoset n 2 (1 : ZMod n)) = 4 * s ∧
      #(ZMod.cyclotomicCoset n 2 (3 : ZMod n)) = 4 * s := by
  intro n
  have hn_pos : 0 < n := typeOne_n_pos (by omega)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have h2s : 4 ≤ 2 ^ s := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs)
  have h8s1 : 8 * s + 1 < n := typeOne_eight_mul_add_one_lt_n hs
  have hlem1 := (lem_sec3_of_two_le hs).2 1 odd_one (by omega) (by omega)
  have hlem3 := (lem_sec3_of_two_le hs).2 3 (by decide) (by omega) (by omega)
  have hcop : Nat.Coprime 2 n := typeOne_n_odd (by omega)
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

end PrimitiveRootsAndCosets

/-! ### 2. Parameters of `C_{(2, n, 3, 1)}` and its dual (`thm_one1` and Examples 4.3–4.4) -/

section TypeOneThreeOne

/-- **Theorem 4.2 (`thm-one1`)**: for `s ≥ 2`, `n = (2^{2s} + 1)(2^s - 1)`, and a primitive `n`-th
root of unity `β ∈ K` (`|K| = 2^{4s}`), `C_{(2, n, 3, 1)}` has parameters `[n, n - 4s, 3]`, and
`(C_{(2, n, 3, 1)})^⊥` has parameters `[n, 4s, 2^{3s - 1} - 2^{2s - 1}]` and weight distribution
`B_0 = 1`, `B_{2^{3s - 1} - 2^{2s - 1}} = 2^{4s} - 1 - n`, `B_{2^{3s - 1}} = n`. -/
theorem thm_one1 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {s : ℕ} (hs : 2 ≤ s)
    (hcard : Fintype.card K = 2 ^ (4 * s))
    {β : K} (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) n β 3 1) = n - 4 * s ∧
    (Coding.bchCode (ZMod 2) n β 3 1 : Set (Fin n → ZMod 2)).hammingMinDist = 3 ∧
    Module.finrank (ZMod 2) (Submodule.euclideanDual (Coding.bchCode (ZMod 2) n β 3 1)) =
      4 * s ∧
    (Submodule.euclideanDual (Coding.bchCode (ZMod 2) n β 3 1) :
      Set (Fin n → ZMod 2)).hammingMinDist = 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) ∧
    ∀ w : ℕ,
      (Submodule.euclideanDual (Coding.bchCode (ZMod 2) n β 3 1) :
        Set (Fin n → ZMod 2)).weightDistribution w =
        if w = 0 then 1
        else if w = 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) then 2 ^ (4 * s) - 1 - n
        else if w = 2 ^ (3 * s - 1) then n
        else 0 := by
  intro n inst
  have hn_pos : 0 < n := typeOne_n_pos (by omega)
  set C := Coding.bchCode (ZMod 2) n β 3 1
  set D := Submodule.euclideanDual C
  have h2s : 4 ≤ 2 ^ s := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs)
  have hcoset1 : #(ZMod.cyclotomicCoset n 2 (1 : ZMod n)) = 4 * s := by
    simpa using ((lem_sec3_of_two_le hs).2 1 odd_one (by omega) (by omega)).2
  have hdim : Module.finrank (ZMod 2) C = n - 4 * s := by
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
  have h4s_lt_n : 4 * s < n := typeOne_four_mul_lt_n hs
  have hdual_dim : Module.finrank (ZMod 2) D = 4 * s := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    rw [hdim, Fintype.card_fin] at hsum
    exact Nat.add_left_cancel (hsum.trans (Nat.sub_add_cancel h4s_lt_n.le).symm)
  have hdual_wt : ∀ w : ℕ, (D : Set (Fin n → ZMod 2)).weightDistribution w =
      if w = 0 then 1
      else if w = 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) then 2 ^ (4 * s) - 1 - n
      else if w = 2 ^ (3 * s - 1) then n
      else 0 :=
    fun w ↦ weightDistribution_bchCode_typeOne_dual (by omega) hcard hβ w
  let v := 2 ^ (s - 1)
  obtain ⟨hv2, h2s_eq, h2s1_eq, h2s2_eq, h3s1_eq, h4s_eq⟩ := typeOne_pow_rel hs
  change 2 ≤ v at hv2
  change 2 ^ s = 2 * v at h2s_eq
  change 2 ^ (2 * s - 1) = 2 * v ^ 2 at h2s1_eq
  change 2 ^ (2 * s) = 4 * v ^ 2 at h2s2_eq
  change 2 ^ (3 * s - 1) = 4 * v ^ 3 at h3s1_eq
  change 2 ^ (4 * s) = 16 * v ^ 4 at h4s_eq
  let w1 := 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1)
  let w2 := 2 ^ (3 * s - 1)
  have hw1_pos : 0 < w1 := by
    have hlt : 2 * v ^ 2 < 4 * v ^ 3 := by
      have : 2 * v ^ 2 * 1 < 2 * v ^ 2 * (2 * v) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      linarith
    dsimp only [w1]
    rw [h3s1_eq, h2s1_eq]
    omega
  have hw1_lt_w2 : w1 < w2 := by
    have hpos : 0 < 2 ^ (2 * s - 1) := by positivity
    omega
  have hw2_lt_n : w2 < n := by
    dsimp only [w2, n]
    rw [h3s1_eq, h2s2_eq, h2s_eq]
    zify [show 1 ≤ 2 * v by omega]
    have hdiff : (4 * (v : ℤ) ^ 2 + 1) * (2 * (v : ℤ) - 1) - 4 * (v : ℤ) ^ 3 =
        4 * (v : ℤ) ^ 2 * ((v : ℤ) - 1) + (2 * (v : ℤ) - 1) := by ring
    have hvz : (2 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv2
    have hpos_d : (0 : ℤ) < 4 * (v : ℤ) ^ 2 * ((v : ℤ) - 1) + (2 * (v : ℤ) - 1) := by
      have : (0 : ℤ) < (v : ℤ) - 1 := by omega
      have : (0 : ℤ) < 2 * (v : ℤ) - 1 := by omega
      positivity
    linarith
  have hn_lt_4s : n < 2 ^ (4 * s) - 1 := by
    have hmul : 2 ^ (4 * s) - 1 = (2 ^ s + 1) * n := by
      dsimp only [n]
      zify [Nat.one_le_pow (4 * s) 2 (by decide), Nat.one_le_pow s 2 (by decide)]
      rw [show 4 * s = s * 4 by ring, show 2 * s = s * 2 by ring, pow_mul, pow_mul]
      ring
    rw [hmul]
    exact lt_mul_of_one_lt_left hn_pos (by omega)
  have hdual_d : (D : Set (Fin n → ZMod 2)).hammingMinDist = w1 := by
    refine hammingMinDist_eq_of_weightDistribution hw1_pos (fun w hw0 hlt ↦ ?_) ?_
    · rw [hdual_wt w]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_trans hlt hw1_lt_w2).ne]
    · rw [hdual_wt w1, ite_eq_right_iff.mpr fun h ↦ absurd h hw1_pos.ne',
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      omega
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
      (w1 : ℤ) ^ 3 * ((2 ^ (4 * s) - 1 - n : ℕ) : ℤ) + (w2 : ℤ) ^ 3 * (n : ℤ) := by
    have hw1_mem : w1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hw2_mem : w2 ∈ (Finset.range (n + 1)).erase w1 :=
      Finset.mem_erase.mpr ⟨hw1_lt_w2.ne', Finset.mem_range.mpr (by omega)⟩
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
    have hBw1 : (D : Set (Fin n → ZMod 2)).weightDistribution w1 = 2 ^ (4 * s) - 1 - n := by
      rw [hdual_wt w1, ite_eq_right_iff.mpr fun h ↦ absurd h hw1_pos.ne',
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hBw2 : (D : Set (Fin n → ZMod 2)).weightDistribution w2 = n := by
      rw [hdual_wt w2, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h hw1_lt_w2.ne',
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hrest, add_zero, hBw1, hBw2]
  rw [hsum_eval] at hpless
  have hpoly : 8 * ((w1 : ℤ) ^ 3 * ((2 ^ (4 * s) - 1 - n : ℕ) : ℤ) + (w2 : ℤ) ^ 3 * (n : ℤ)) =
      (2 ^ (4 * s) : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) + 3) -
        (2 * (v : ℤ) - 2) * (2 * (v : ℤ) - 1) * (4 * (v : ℤ) ^ 2 + 1)) := by
    have hle_w : 2 ^ (2 * s - 1) ≤ 2 ^ (3 * s - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hle_1 : 1 ≤ 2 ^ (4 * s) := Nat.one_le_pow _ 2 (by decide)
    have hw1_z : (w1 : ℤ) = 4 * (v : ℤ) ^ 3 - 2 * (v : ℤ) ^ 2 := by
      dsimp only [w1]
      rw [Int.ofNat_sub hle_w, h3s1_eq, h2s1_eq]; push_cast; ring
    have hw2_z : (w2 : ℤ) = 4 * (v : ℤ) ^ 3 := by
      dsimp only [w2]
      rw [h3s1_eq]; push_cast; ring
    have hn_z : (n : ℤ) = (4 * (v : ℤ) ^ 2 + 1) * (2 * (v : ℤ) - 1) := by
      dsimp only [n]
      rw [Nat.cast_mul, h2s2_eq, Int.ofNat_sub (by omega : 1 ≤ 2 ^ s), h2s_eq]; push_cast; ring
    have h4s_z : ((2 ^ (4 * s) : ℕ) : ℤ) = 16 * (v : ℤ) ^ 4 := by exact_mod_cast h4s_eq
    have hsub_z : ((2 ^ (4 * s) - 1 - n : ℕ) : ℤ) = 16 * (v : ℤ) ^ 4 - 1 - (n : ℤ) := by
      rw [Int.ofNat_sub hn_lt_4s.le, Int.ofNat_sub hle_1, h4s_z]; push_cast; ring
    have h4s_z' : (2 ^ (4 * s) : ℤ) = 16 * (v : ℤ) ^ 4 := by exact_mod_cast h4s_eq
    rw [hw1_z, hw2_z, hsub_z, hn_z, h4s_z']
    ring
  rw [hpoly] at hpless
  have hcancel := mul_left_cancel₀ (by positivity : (2 ^ (4 * s) : ℤ) ≠ 0) hpless
  simp only [Nat.cast_zero, mul_zero, add_zero] at hcancel
  have hA3_eq : 6 * ((C : Set (Fin n → ZMod 2)).weightDistribution 3 : ℤ) =
      (2 * (v : ℤ) - 2) * (2 * (v : ℤ) - 1) * (4 * (v : ℤ) ^ 2 + 1) := by linarith
  have hA3_pos : 0 < (C : Set (Fin n → ZMod 2)).weightDistribution 3 := by
    have hvz : (2 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv2
    have hpos_rhs : 0 < (2 * (v : ℤ) - 2) * (2 * (v : ℤ) - 1) * (4 * (v : ℤ) ^ 2 + 1) :=
      mul_pos (mul_pos (by omega) (by omega)) (by positivity)
    omega
  obtain ⟨x, hx, hxwt⟩ :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hA3_pos.ne'
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hxwt; omega
  have hd_le : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ 3 := by
    simpa [hxwt] using Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
  exact ⟨hdim, le_antisymm hd_le hd_ge, hdual_dim, hdual_d, hdual_wt⟩

/-- **Example 4.3 (`s = 2`)**: `C_{(2, 51, 3, 1)}` has parameters `[51, 43, 3]`, and its dual has
parameters `[51, 8, 24]` and weight enumerator `1 + 204z^{24} + 51z^{32}`. -/
theorem ex_typeOne_s2 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = 2 ^ 8) {β : K} (hβ : IsPrimitiveRoot β 51) :
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 51 β 3 1) = 43 ∧
    (Coding.bchCode (ZMod 2) 51 β 3 1 : Set (Fin 51 → ZMod 2)).hammingMinDist = 3 ∧
    Module.finrank (ZMod 2) (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 51 β 3 1)) = 8 ∧
    (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 51 β 3 1) :
      Set (Fin 51 → ZMod 2)).hammingMinDist = 24 ∧
    ∀ w : ℕ,
      (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 51 β 3 1) :
        Set (Fin 51 → ZMod 2)).weightDistribution w =
        if w = 0 then 1 else if w = 24 then 204 else if w = 32 then 51 else 0 := by
  simpa using thm_one1 (K := K) (s := 2) (by decide) hcard hβ

/-- Concrete `GaloisField 2 8` witness for Example 4.3 (`s = 2`). -/
theorem exists_ex_typeOne_s2_galoisField :
    ∃ β : GaloisField 2 8, IsPrimitiveRoot β 51 ∧
      Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 51 β 3 1) = 43 ∧
      (Coding.bchCode (ZMod 2) 51 β 3 1 : Set (Fin 51 → ZMod 2)).hammingMinDist = 3 ∧
      Module.finrank (ZMod 2)
          (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 51 β 3 1)) = 8 ∧
      (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 51 β 3 1) :
        Set (Fin 51 → ZMod 2)).hammingMinDist = 24 ∧
      ∀ w : ℕ,
        (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 51 β 3 1) :
          Set (Fin 51 → ZMod 2)).weightDistribution w =
          if w = 0 then 1 else if w = 24 then 204 else if w = 32 then 51 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 8) = 2 ^ 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 8 (by decide)
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeOne_galoisField (s := 2) (by decide)
  exact ⟨β, hβ, ex_typeOne_s2 hcard hβ⟩

/-- **Example 4.4 (`s = 3`)**: `C_{(2, 455, 3, 1)}` has parameters `[455, 443, 3]`, and its dual
has parameters `[455, 12, 224]` and weight enumerator `1 + 3640z^{224} + 455z^{256}`. -/
theorem ex_typeOne_s3 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = 2 ^ 12) {β : K} (hβ : IsPrimitiveRoot β 455) :
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 455 β 3 1) = 443 ∧
    (Coding.bchCode (ZMod 2) 455 β 3 1 : Set (Fin 455 → ZMod 2)).hammingMinDist = 3 ∧
    Module.finrank (ZMod 2) (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 455 β 3 1)) = 12 ∧
    (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 455 β 3 1) :
      Set (Fin 455 → ZMod 2)).hammingMinDist = 224 ∧
    ∀ w : ℕ,
      (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 455 β 3 1) :
        Set (Fin 455 → ZMod 2)).weightDistribution w =
        if w = 0 then 1 else if w = 224 then 3640 else if w = 256 then 455 else 0 := by
  simpa using thm_one1 (K := K) (s := 3) (by decide) hcard hβ

/-- Concrete `GaloisField 2 12` witness for Example 4.4 (`s = 3`). -/
theorem exists_ex_typeOne_s3_galoisField :
    ∃ β : GaloisField 2 12, IsPrimitiveRoot β 455 ∧
      Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 455 β 3 1) = 443 ∧
      (Coding.bchCode (ZMod 2) 455 β 3 1 : Set (Fin 455 → ZMod 2)).hammingMinDist = 3 ∧
      Module.finrank (ZMod 2)
          (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 455 β 3 1)) = 12 ∧
      (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 455 β 3 1) :
        Set (Fin 455 → ZMod 2)).hammingMinDist = 224 ∧
      ∀ w : ℕ,
        (Submodule.euclideanDual (Coding.bchCode (ZMod 2) 455 β 3 1) :
          Set (Fin 455 → ZMod 2)).weightDistribution w =
          if w = 0 then 1 else if w = 224 then 3640 else if w = 256 then 455 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 12) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 12) = 2 ^ 12 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 12 (by decide)
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeOne_galoisField (s := 3) (by decide)
  exact ⟨β, hβ, ex_typeOne_s3 hcard hβ⟩

end TypeOneThreeOne

/-! ### 3. Distance-optimal extended codes `\overline{C_{(2, n, 3, 1)}}` (`thm_one2`) -/

section TypeOneExtendedThreeOne

private lemma poly_thm_one2_pos {u : ℤ} (hu : 4 ≤ u) :
    4 * u ^ 4 < ((u ^ 2 + 1) * (u - 1)) ^ 2 + 3 * ((u ^ 2 + 1) * (u - 1)) + 4 := by
  have hdiff : ((u ^ 2 + 1) * (u - 1)) ^ 2 + 3 * ((u ^ 2 + 1) * (u - 1)) + 4 - 4 * u ^ 4 =
      (u - 3) * u ^ 5 + (u - 2) * u ^ 4 + (u - 1) * u ^ 3 + u + 2 := by ring
  have hpos : 0 < (u - 3) * u ^ 5 + (u - 2) * u ^ 4 + (u - 1) * u ^ 3 + u + 2 := by
    have : 0 < u - 3 := by omega
    have : 0 < u - 2 := by omega
    have : 0 < u - 1 := by omega
    have : 0 < u := by omega
    positivity
  linarith

private lemma thm_one2_weight_order {v : ℤ} (hv : 2 ≤ v) :
    let n : ℤ := (4 * v ^ 2 + 1) * (2 * v - 1)
    let w1 : ℤ := 4 * v ^ 3 - 2 * v ^ 2
    let w2 : ℤ := 4 * v ^ 3
    let u1 : ℤ := n + 1 - w2
    let u2 : ℤ := n + 1 - w2 + 2 * v ^ 2
    0 < u1 ∧ u1 < w1 ∧ w1 < u2 ∧ u2 < w2 ∧ w2 < n + 1 := by
  intro n w1 w2 u1 u2
  have h1 : 0 < v - 1 := by omega
  have h2 : 0 < v := by omega
  have d1 : u1 = 4 * v ^ 2 * (v - 1) + 2 * v := by dsimp only [u1, w2, n]; ring
  have d2 : w1 - u1 = 2 * v * (v - 1) := by dsimp only [w1, u1, w2, n]; ring
  have d3 : u2 - w1 = 2 * v := by dsimp only [u2, w1, w2, n]; ring
  have d4 : w2 - u2 = 2 * v * (v - 1) := by dsimp only [w2, u2, n]; ring
  have d5 : (n + 1) - w2 = u1 := rfl
  have p1 : 0 < u1 := by rw [d1]; positivity
  have p2 : 0 < w1 - u1 := by rw [d2]; positivity
  have p3 : 0 < u2 - w1 := by rw [d3]; positivity
  have p4 : 0 < w2 - u2 := by rw [d4]; positivity
  omega

private lemma thm_one2_dual_wt_arith {n q w1 w2 u1 u2 : ℕ}
    (h12 : u1 < w1) (h23 : w1 < u2) (h45 : w2 < n + 1)
    (hu1_eq : u1 + w2 = n + 1) (hu2_eq : u2 + w1 = n + 1) (w : ℕ) (hw : w ≤ n + 1) :
    (if w = 0 then 1 else if w = w1 then q else if w = w2 then n else 0) +
      (if n + 1 - w = 0 then 1 else if n + 1 - w = w1 then q
        else if n + 1 - w = w2 then n else 0) =
      if w = 0 then 1 else if w = u1 then n else if w = w1 then q
        else if w = u2 then q else if w = w2 then n else if w = n + 1 then 1 else 0 := by
  have hp {p : Prop} [Decidable p] {x y : ℕ} (h : p) : (if p then x else y) = x :=
    ite_eq_left_iff.mpr fun h' ↦ absurd h h'
  have hn {p : Prop} [Decidable p] {x y : ℕ} (h : ¬ p) : (if p then x else y) = y :=
    ite_eq_right_iff.mpr fun h' ↦ absurd h' h
  set w' := n + 1 - w
  have hw' : w' + w = n + 1 := Nat.sub_add_cancel hw
  by_cases h0 : w = 0
  · subst w
    simp only [ite_true, hn (by omega : w' ≠ 0), hn (by omega : w' ≠ w1),
      hn (by omega : w' ≠ w2), add_zero]
  by_cases h_u1 : w = u1
  · subst w
    simp only [hn h0, hn (by omega : u1 ≠ w1), hn (by omega : u1 ≠ w2), ite_true,
      hn (by omega : w' ≠ 0), hn (by omega : w' ≠ w1), hp (by omega : w' = w2), zero_add]
  by_cases h_w1 : w = w1
  · subst w
    simp only [hn h0, hn h_u1, ite_true, hn (by omega : w' ≠ 0),
      hn (by omega : w' ≠ w1), hn (by omega : w' ≠ w2), add_zero]
  by_cases h_u2 : w = u2
  · subst w
    simp only [hn h0, hn h_u1, hn h_w1, hn (by omega : u2 ≠ w2), ite_true,
      hn (by omega : w' ≠ 0), hp (by omega : w' = w1), zero_add]
  by_cases h_w2 : w = w2
  · subst w
    simp only [hn h0, hn h_u1, hn h_w1, hn h_u2, ite_true,
      hn (by omega : w' ≠ 0), hn (by omega : w' ≠ w1), hn (by omega : w' ≠ w2), add_zero]
  by_cases h_n1 : w = n + 1
  · subst w
    simp only [hn h0, hn h_u1, hn h_w1, hn h_u2, hn h_w2, ite_true,
      hp (by omega : w' = 0), zero_add]
  simp only [hn h0, hn h_u1, hn h_w1, hn h_u2, hn h_w2, hn h_n1, hn (by omega : w' ≠ 0),
    hn (by omega : w' ≠ w1), hn (by omega : w' ≠ w2), add_zero]

/-- **Theorem 4.5 (`thm-one2`)**: for `s ≥ 2`, `n = (2^{2s} + 1)(2^s - 1)`, and a primitive `n`-th
root of unity `β ∈ K` (`|K| = 2^{4s}`), the extended code `\overline{C_{(2, n, 3, 1)}}` has
parameters `[n + 1, n - 4s, 4]` and is distance-optimal with respect to the sphere packing bound,
while its dual has parameters `[n + 1, 4s + 1, n + 1 - 2^{3s - 1}]` and five-weight distribution.
-/
theorem thm_one2 {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {s : ℕ} (hs : 2 ≤ s)
    (hcard : Fintype.card K = 2 ^ (4 * s))
    {β : K} (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
    Module.finrank (ZMod 2) (parityExtension (Coding.bchCode (ZMod 2) n β 3 1)) = n - 4 * s ∧
    (parityExtension (Coding.bchCode (ZMod 2) n β 3 1) :
      Set (Option (Fin n) → ZMod 2)).hammingMinDist = 4 ∧
    IsDistanceOptimal (parityExtension (Coding.bchCode (ZMod 2) n β 3 1)) ∧
    Module.finrank (ZMod 2) (Submodule.euclideanDual
        (parityExtension (Coding.bchCode (ZMod 2) n β 3 1))) = 4 * s + 1 ∧
    (Submodule.euclideanDual (parityExtension (Coding.bchCode (ZMod 2) n β 3 1)) :
      Set (Option (Fin n) → ZMod 2)).hammingMinDist = n + 1 - 2 ^ (3 * s - 1) ∧
    ∀ w : ℕ,
      (Submodule.euclideanDual (parityExtension (Coding.bchCode (ZMod 2) n β 3 1)) :
        Set (Option (Fin n) → ZMod 2)).weightDistribution w =
        if w = 0 then 1
        else if w = n + 1 - 2 ^ (3 * s - 1) then n
        else if w = 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) then 2 ^ (4 * s) - 1 - n
        else if w = n + 1 - 2 ^ (3 * s - 1) + 2 ^ (2 * s - 1) then 2 ^ (4 * s) - 1 - n
        else if w = 2 ^ (3 * s - 1) then n
        else if w = n + 1 then 1
        else 0 := by
  intro n inst
  have hn_pos : 0 < n := typeOne_n_pos (by omega)
  set C := Coding.bchCode (ZMod 2) n β 3 1
  set Cbar := parityExtension C
  obtain ⟨hC_dim, hC_dist, _, _, hD_wt⟩ := thm_one1 hs hcard hβ
  have h4s_lt_n : 4 * s < n := typeOne_four_mul_lt_n hs
  have hCbar_dim : Module.finrank (ZMod 2) Cbar = n - 4 * s := by
    rw [finrank_parityExtension, hC_dim]
  have hCbar_dist : (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist = 4 := by
    rw [hammingMinDist_parityExtension_eq_add_one_of_odd (by rw [hC_dist]; decide), hC_dist]
  have hsp : Fintype.card (ZMod 2) ^
      (Fintype.card (Option (Fin n)) - Module.finrank (ZMod 2) Cbar) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Option (Fin n))) 2 := by
    rw [ZMod.card, Fintype.card_option, Fintype.card_fin, hCbar_dim,
      show n + 1 - (n - 4 * s) = 4 * s + 1 by omega, hammingBallVolume_two_two,
      Nat.add_sub_cancel]
    have hd2 : 2 ∣ (n + 1) * n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]; exact ⟨(2 * k + 1) * k, by ring⟩
      · rw [hk]; exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    obtain ⟨q, hq⟩ := hd2
    have hlt_mul : 2 * 2 ^ (4 * s + 1) < 2 * (1 + (n + 1) + (n + 1) * n / 2) := by
      rw [hq, Nat.mul_div_cancel_left _ (by decide)]
      have h2q : 2 * (1 + (n + 1) + q) = n ^ 2 + 3 * n + 4 := by linarith
      rw [h2q]
      set u := 2 ^ s
      have hu4 : 4 ≤ u := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs)
      have h2s2 : 2 ^ (2 * s) = u ^ 2 := by rw [show 2 * s = s * 2 by ring, pow_mul]
      have h4s : 2 ^ (4 * s) = u ^ 4 := by rw [show 4 * s = s * 4 by ring, pow_mul]
      rw [show 2 * 2 ^ (4 * s + 1) = 4 * 2 ^ (4 * s) by rw [pow_succ]; ring, h4s]
      zify
      rw [show (n : ℤ) = ((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) by
        dsimp only [n]; rw [Nat.cast_mul, h2s2, Int.ofNat_sub (by omega : 1 ≤ u)]; push_cast; ring]
      exact poly_thm_one2_pos (by exact_mod_cast hu4)
    omega
  have hopt : IsDistanceOptimal Cbar :=
    (isDistanceOptimal_of_sphere_packing_bound Cbar 2 (by omega) hsp).2
  have hdual_dim : Module.finrank (ZMod 2) (Submodule.euclideanDual Cbar) = 4 * s + 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual Cbar
    rw [hCbar_dim, Fintype.card_option, Fintype.card_fin] at hsum
    omega
  let v := 2 ^ (s - 1)
  obtain ⟨hv2, h2s_eq, h2s1_eq, h2s2_eq, h3s1_eq, _⟩ := typeOne_pow_rel hs
  change 2 ≤ v at hv2
  change 2 ^ s = 2 * v at h2s_eq
  change 2 ^ (2 * s - 1) = 2 * v ^ 2 at h2s1_eq
  change 2 ^ (2 * s) = 4 * v ^ 2 at h2s2_eq
  change 2 ^ (3 * s - 1) = 4 * v ^ 3 at h3s1_eq
  let w1 := 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1)
  let w2 := 2 ^ (3 * s - 1)
  let u1 := n + 1 - w2
  let u2 := n + 1 - w2 + 2 ^ (2 * s - 1)
  have h2s1_le_w2 : 2 ^ (2 * s - 1) ≤ w2 := Nat.pow_le_pow_right (by decide) (by omega)
  have hw2_lt_n1 : w2 < n + 1 := by
    dsimp only [w2, n]
    rw [h3s1_eq, h2s2_eq, h2s_eq]
    zify [show 1 ≤ 2 * v by omega]
    exact (thm_one2_weight_order (by exact_mod_cast hv2)).2.2.2.2
  have hord_z := thm_one2_weight_order (v := (v : ℤ)) (by exact_mod_cast hv2)
  have hn_z : (n : ℤ) = (4 * (v : ℤ) ^ 2 + 1) * (2 * (v : ℤ) - 1) := by
    dsimp only [n]; rw [Nat.cast_mul, h2s2_eq, Int.ofNat_sub (by omega : 1 ≤ 2 ^ s), h2s_eq]
    push_cast; ring
  have hw2_z : (w2 : ℤ) = 4 * (v : ℤ) ^ 3 := by
    dsimp only [w2]; rw [h3s1_eq]; push_cast; ring
  have hw1_z : (w1 : ℤ) = 4 * (v : ℤ) ^ 3 - 2 * (v : ℤ) ^ 2 := by
    dsimp only [w1]; rw [Int.ofNat_sub h2s1_le_w2, hw2_z, h2s1_eq]; push_cast; ring
  have hu1_z : (u1 : ℤ) = (n : ℤ) + 1 - 4 * (v : ℤ) ^ 3 := by
    dsimp only [u1]; rw [Int.ofNat_sub hw2_lt_n1.le, hw2_z]; push_cast; ring
  have hu2_z : (u2 : ℤ) = (n : ℤ) + 1 - 4 * (v : ℤ) ^ 3 + 2 * (v : ℤ) ^ 2 := by
    dsimp only [u2, u1]; rw [Nat.cast_add, Int.ofNat_sub hw2_lt_n1.le, hw2_z, h2s1_eq]
    push_cast; ring
  have hu1_pos : 0 < u1 := by zify; rw [hu1_z, hn_z]; exact hord_z.1
  have hu1_lt_w1 : u1 < w1 := by zify; rw [hu1_z, hw1_z, hn_z]; exact hord_z.2.1
  have hw1_lt_u2 : w1 < u2 := by zify; rw [hw1_z, hu2_z, hn_z]; exact hord_z.2.2.1
  have hu2_lt_w2 : u2 < w2 := by zify; rw [hu2_z, hw2_z, hn_z]; exact hord_z.2.2.2.1
  have hu2_add : u2 + w1 = n + 1 := by dsimp only [u2, u1, w1]; omega
  have heven : BinaryCode.IsEven (Submodule.euclideanDual C) := by
    rw [BinaryCode.isEven_iff]
    intro x hx
    by_contra hodd
    have hne : (Submodule.euclideanDual C : Set (Fin n → ZMod 2)).weightDistribution
        (hammingNorm x) ≠ 0 :=
      (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨x, hx, rfl⟩
    rw [hD_wt (hammingNorm x)] at hne
    have hcases : hammingNorm x = 0 ∨ hammingNorm x = w1 ∨ hammingNorm x = w2 := by
      by_contra hnone; push Not at hnone
      have hne1 : hammingNorm x ≠ 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) := hnone.2.1
      have hne2 : hammingNorm x ≠ 2 ^ (3 * s - 1) := hnone.2.2
      simp [hnone.1, hne1, hne2] at hne
    rcases hcases with h0 | h1 | h2
    · exact hodd (h0 ▸ Even.zero)
    · rw [h1] at hodd
      obtain ⟨a, ha⟩ := even_iff_two_dvd.mpr (dvd_pow_self 2 (show 3 * s - 1 ≠ 0 by omega))
      obtain ⟨b, hb⟩ := even_iff_two_dvd.mpr (dvd_pow_self 2 (show 2 * s - 1 ≠ 0 by omega))
      exact hodd (even_iff_two_dvd.mpr ⟨a - b, by dsimp only [w1]; omega⟩)
    · rw [h2] at hodd
      exact hodd (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
  have hdual_wt : ∀ w : ℕ,
      (Submodule.euclideanDual Cbar : Set (Option (Fin n) → ZMod 2)).weightDistribution w =
        if w = 0 then 1
        else if w = u1 then n
        else if w = w1 then 2 ^ (4 * s) - 1 - n
        else if w = u2 then 2 ^ (4 * s) - 1 - n
        else if w = w2 then n
        else if w = n + 1 then 1
        else 0 := by
    intro w
    rw [weightDistribution_euclideanDual_parityExtension_of_isEven heven w, Fintype.card_fin]
    by_cases hw : w ≤ n + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, hD_wt w, hD_wt (n + 1 - w)]
      exact thm_one2_dual_wt_arith hu1_lt_w1 hw1_lt_u2 hw2_lt_n1
        (Nat.sub_add_cancel hw2_lt_n1.le) hu2_add w hw
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      symm
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
  have hdual_d :
      (Submodule.euclideanDual Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist = u1 := by
    refine hammingMinDist_eq_of_weightDistribution hu1_pos (fun w hw0 hlt ↦ ?_) ?_
    · rw [hdual_wt w]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
    · rw [hdual_wt u1, ite_eq_right_iff.mpr fun h ↦ absurd h hu1_pos.ne',
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact hn_pos
  exact ⟨hCbar_dim, hCbar_dist, hopt, hdual_dim, hdual_d, hdual_wt⟩

end TypeOneExtendedThreeOne

/-! ### 4. Distance-optimal codes `C_{(2, n, 6, 0)}` (`thm_one2_add`) -/

section TypeOneSixZero

/-- **Theorem 4.6 (`thm-one2-add`)**: for `s ≥ 8` and `n = (2^{2s} + 1)(2^s - 1)`, the BCH code
`C_{(2, n, 6, 0)}` has parameters `[n, n - 8s - 1, 6]` and is distance-optimal with respect to the
sphere packing bound. -/
theorem thm_one2_add {K : Type*} [Field K] [Algebra (ZMod 2) K] {s : ℕ}
    (hs : 8 ≤ s) {β : K} (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) n β 6 0) = n - 8 * s - 1 ∧
    (Coding.bchCode (ZMod 2) n β 6 0 : Set (Fin n → ZMod 2)).hammingMinDist = 6 ∧
    IsDistanceOptimal (Coding.bchCode (ZMod 2) n β 6 0) := by
  intro n inst
  obtain ⟨hn_pos, hne13, hdisj13, hc1, hc3⟩ := typeOne_one_three_cosets (by omega : 2 ≤ s)
  set C := Coding.bchCode (ZMod 2) n β 6 0
  have h8s1_lt_n : 8 * s + 1 < n := typeOne_eight_mul_add_one_lt_n (by omega)
  have hcop : Nat.Coprime 2 n := typeOne_n_odd (by omega)
  have hdisj01 : Disjoint (ZMod.cyclotomicCoset n 2 (0 : ZMod n))
      (ZMod.cyclotomicCoset n 2 (1 : ZMod n)) :=
    disjoint_cyclotomicCoset_zero_of_card_gt_one hcop (by rw [hc1]; omega)
  have hdisj03 : Disjoint (ZMod.cyclotomicCoset n 2 (0 : ZMod n))
      (ZMod.cyclotomicCoset n 2 (3 : ZMod n)) :=
    disjoint_cyclotomicCoset_zero_of_card_gt_one hcop (by rw [hc3]; omega)
  have h1val : (1 : ZMod n).val = 1 := by
    have := ZMod.val_natCast_of_lt (by omega : 1 < n); simpa using this
  have h3val : (3 : ZMod n).val = 3 := by
    have := ZMod.val_natCast_of_lt (by omega : 3 < n); simpa using this
  have hne01 : (0 : ZMod n) ≠ 1 := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [ZMod.val_zero, h1val] at hv; exact one_ne_zero hv.symm
  have hne03 : (0 : ZMod n) ≠ 3 := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [ZMod.val_zero, h3val] at hv; exact (by decide : 0 ≠ 3) hv
  let T : Finset (ZMod n) := {0, 1, 3}
  have hdim : Module.finrank (ZMod 2) C = n - 8 * s - 1 := by
    have hfin := finrank_bchCode_of_coset_reps (F := ZMod 2) hβ (δ := 6) (b := 0) (T := T)
      (fun j hj ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
          rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by simp [T], by rw [ZMod.card 2]; simp⟩
        · exact ⟨1, by simp [T], by
            rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset n 2 1⟩
        · exact ⟨1, by simp [T], ZMod.mem_cyclotomicCoset.mpr ⟨1, by simp⟩⟩
        · exact ⟨3, by simp [T], by
            rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset n 2 3⟩
        · exact ⟨1, by simp [T], ZMod.mem_cyclotomicCoset.mpr ⟨2, by norm_num⟩⟩)
      (fun γ hγ ↦ by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hγ
        rcases hγ with rfl | rfl | rfl
        · exact ⟨0, by decide, by rw [ZMod.card 2]; simp⟩
        · exact ⟨1, by decide, by
            rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset n 2 1⟩
        · exact ⟨3, by decide, by
            rw [ZMod.card 2]; simpa using ZMod.self_mem_cyclotomicCoset n 2 3⟩)
      (by
        intro x hx y hy hxy
        rw [ZMod.card 2]
        simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hdisj01
        · exact hdisj03
        · exact hdisj01.symm
        · exact absurd rfl hxy
        · exact hdisj13
        · exact hdisj03.symm
        · exact hdisj13.symm
        · exact absurd rfl hxy)
    have hsumT : ∑ γ ∈ T, #(ZMod.cyclotomicCoset n 2 γ) = 8 * s + 1 := by
      dsimp only [T]
      rw [Finset.sum_insert (by simp [hne01, hne03]), Finset.sum_insert (by simp [hne13]),
        Finset.sum_singleton, ZMod.cyclotomicCoset_zero, Finset.card_singleton, hc1, hc3]
      omega
    rw [ZMod.card 2, hsumT] at hfin
    omega
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hd_ge : 6 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist :=
    Coding.bch_le_hammingMinDist_bchCode (ZMod 2) hβ hC_ne
  have hsp : Fintype.card (ZMod 2) ^
      (Fintype.card (Fin n) - Module.finrank (ZMod 2) C) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin n)) 3 := by
    rw [ZMod.card, Fintype.card_fin, hdim, show n - (n - 8 * s - 1) = 8 * s + 1 by omega]
    obtain ⟨hv2, h2s_eq, _, h2s2_eq, h3s1_eq, _⟩ := typeOne_pow_rel (by omega : 2 ≤ s)
    set v := 2 ^ (s - 1)
    have hn_ge : 2 ^ (3 * s - 1) ≤ n - 2 := by
      change 2 ^ (3 * s - 1) ≤ (2 ^ (2 * s) + 1) * (2 ^ s - 1) - 2
      rw [h3s1_eq, h2s2_eq, h2s_eq]
      have hge2 : 2 ≤ (4 * v ^ 2 + 1) * (2 * v - 1) := by
        have h1 : 1 ≤ 4 * v ^ 2 + 1 := by omega
        have h2 : 3 ≤ 2 * v - 1 := by omega
        exact (show 2 ≤ 1 * 3 by decide).trans (Nat.mul_le_mul h1 h2)
      zify [hge2, show 1 ≤ 2 * v by omega]
      have hdiff : (4 * (v : ℤ) ^ 2 + 1) * (2 * (v : ℤ) - 1) - 2 - 4 * (v : ℤ) ^ 3 =
          4 * (v : ℤ) ^ 2 * ((v : ℤ) - 1) + (2 * (v : ℤ) - 3) := by ring
      have hvz : (2 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv2
      have hnn : (0 : ℤ) ≤ 4 * (v : ℤ) ^ 2 * ((v : ℤ) - 1) + (2 * (v : ℤ) - 3) := by
        have : (0 : ℤ) ≤ (v : ℤ) - 1 := by omega
        have : (0 : ℤ) ≤ 2 * (v : ℤ) - 3 := by omega
        positivity
      linarith
    have hpow_mul : 2 ^ (9 * s - 3) ≤ n * (n - 1) * (n - 2) := by
      rw [show 9 * s - 3 = (3 * s - 1) + (3 * s - 1) + (3 * s - 1) by omega, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (hn_ge.trans (Nat.sub_le n 2))
        (hn_ge.trans (Nat.sub_le_sub_left (by decide) n))) hn_ge
    have hpow_cmp : 6 * (2 ^ (8 * s + 1) + 1) ≤ 2 ^ (9 * s - 3) := by
      have hexp : 2 ^ (8 * s + 4) ≤ 2 ^ (9 * s - 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h8 : 2 ^ (8 * s + 4) = 8 * 2 ^ (8 * s + 1) := by
        rw [show 8 * s + 4 = (8 * s + 1) + 3 by omega, pow_add]; ring
      have h2ge3 : 3 ≤ 2 ^ (8 * s + 1) :=
        le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hlt_6 : 6 * (2 ^ (8 * s + 1) + 1) ≤ n * (n - 1) * (n - 2) := hpow_cmp.trans hpow_mul
    have hlt_div : 2 ^ (8 * s + 1) < n * (n - 1) * (n - 2) / 6 := by
      have hmod := Nat.div_add_mod (n * (n - 1) * (n - 2)) 6
      have hrem : n * (n - 1) * (n - 2) % 6 < 6 := Nat.mod_lt _ (by decide)
      omega
    rw [hammingBallVolume_two_three]
    omega
  have hopt := isDistanceOptimal_of_sphere_packing_bound C 3 hd_ge hsp
  exact ⟨hdim, hopt.1, hopt.2⟩

end TypeOneSixZero

/-! ### 5. The codes `C_{(2, n, 5, 1)}`, Conjecture 4.8, Remark 4.9, and Examples 4.10–4.11 -/

section TypeOneFiveOne

private lemma bchGenPoly_typeOne_five_one {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {s : ℕ} (hs : 2 ≤ s) {β : K}
    (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
    Coding.bchGenPoly (ZMod 2) n β 5 1 = minpoly (ZMod 2) β * minpoly (ZMod 2) (β ^ 3) := by
  intro n inst
  obtain ⟨hn_pos, hne13, hdisj13, _, _⟩ := typeOne_one_three_cosets hs
  have h8s1 : 8 * s + 1 < n := typeOne_eight_mul_add_one_lt_n hs
  have hprod := bchGenPoly_eq_prod_of_coset_reps (F := ZMod 2) hβ (δ := 5) (b := 1)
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
  have h1val : (1 : ZMod n).val = 1 := by
    have := ZMod.val_natCast_of_lt (by omega : 1 < n); simpa using this
  have h3val : (3 : ZMod n).val = 3 := by
    have := ZMod.val_natCast_of_lt (by omega : 3 < n); simpa using this
  rw [hprod, Finset.prod_pair hne13, h1val, h3val, pow_one]

private lemma finrank_bchCode_typeOne_five_one {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {s : ℕ} (hs : 2 ≤ s) {β : K}
    (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) n β 5 1) = n - 8 * s := by
  intro n inst
  obtain ⟨hn_pos, hne13, hdisj13, hc1, hc3⟩ := typeOne_one_three_cosets hs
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
  rw [hfin]
  omega

private lemma five_le_hammingMinDist_bchCode_typeOne_five_one {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {s : ℕ} (hs : 2 ≤ s) {β : K}
    (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
    5 ≤ (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist := by
  intro n inst
  have hdim : Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) n β 5 1) = n - 8 * s :=
    finrank_bchCode_typeOne_five_one hs hβ
  have h8s_lt_n : 8 * s < n := by have := typeOne_eight_mul_add_one_lt_n hs; omega
  have hC_ne : Coding.bchCode (ZMod 2) n β 5 1 ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  exact Coding.bch_le_hammingMinDist_bchCode (ZMod 2) hβ hC_ne

private lemma poly_thm_s31_C_pos {u : ℤ} (hu : 16 ≤ u) :
    0 < u ^ 5 - 8 * u ^ 4 - 3 * u ^ 3 - 4 * u ^ 2 + 3 * u - 8 := by
  have hfac : u ^ 5 - 8 * u ^ 4 - 3 * u ^ 3 - 4 * u ^ 2 + 3 * u - 8 =
      (u - 16) * u ^ 4 + 8 * (u - 16) * u ^ 3 + 125 * (u - 16) * u ^ 2 +
        1996 * (u - 16) * u + 31939 * (u - 16) + 511016 := by ring
  have h1 : 0 ≤ u - 16 := by omega
  have h2 : 0 ≤ u := by omega
  rw [hfac]
  positivity

private lemma poly_thm_s31_Cbar_pos {u : ℤ} (hu : 16 ≤ u) :
    0 < u ^ 6 - 14 * u ^ 5 - 9 * u ^ 4 - u ^ 3 - 11 * u - 6 := by
  have hfac : u ^ 6 - 14 * u ^ 5 - 9 * u ^ 4 - u ^ 3 - 11 * u - 6 =
      (u - 16) * u ^ 5 + 2 * (u - 16) * u ^ 4 + 23 * (u - 16) * u ^ 3 +
        367 * (u - 16) * u ^ 2 + 5872 * (u - 16) * u + 93941 * (u - 16) + 1503050 := by ring
  have h1 : 0 ≤ u - 16 := by omega
  have h2 : 0 ≤ u := by omega
  rw [hfac]
  positivity

/-- **Theorem 4.7 (`thm-s31`)**: for `s ≥ 4` and `n = (2^{2s} + 1)(2^s - 1)`, `C_{(2, n, 5, 1)}` has
parameters `[n, n - 8s, 5 ≤ d ≤ 6]`, and its extended code `\overline{C_{(2, n, 5, 1)}}` has
parameters `[n + 1, n - 8s, 6]` and is distance-optimal with respect to the sphere packing bound.
-/
theorem thm_s31 {K : Type*} [Field K] [Algebra (ZMod 2) K] {s : ℕ} (hs : 4 ≤ s)
    {β : K} (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) n β 5 1) = n - 8 * s ∧
    5 ≤ (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist ∧
    (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist ≤ 6 ∧
    Module.finrank (ZMod 2) (parityExtension (Coding.bchCode (ZMod 2) n β 5 1)) = n - 8 * s ∧
    (parityExtension (Coding.bchCode (ZMod 2) n β 5 1) :
      Set (Option (Fin n) → ZMod 2)).hammingMinDist = 6 ∧
    IsDistanceOptimal (parityExtension (Coding.bchCode (ZMod 2) n β 5 1)) := by
  intro n inst
  have hn_pos : 0 < n := typeOne_n_pos (by omega)
  set C := Coding.bchCode (ZMod 2) n β 5 1
  set Cbar := parityExtension C
  have hdim : Module.finrank (ZMod 2) C = n - 8 * s :=
    finrank_bchCode_typeOne_five_one (by omega) hβ
  have hd_ge : 5 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist :=
    five_le_hammingMinDist_bchCode_typeOne_five_one (by omega) hβ
  have h8s_lt_n : 8 * s < n := by have := typeOne_eight_mul_add_one_lt_n (by omega : 2 ≤ s); omega
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  set u := 2 ^ s
  have hu16 : 16 ≤ u := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs)
  have h2s2 : 2 ^ (2 * s) = u ^ 2 := by rw [show 2 * s = s * 2 by ring, pow_mul]
  have h8s : 2 ^ (8 * s) = u ^ 8 := by rw [show 8 * s = s * 8 by ring, pow_mul]
  have hn_ge2 : 2 ≤ n := by omega
  have hsp_C : Fintype.card (ZMod 2) ^ (Fintype.card (Fin n) - Module.finrank (ZMod 2) C) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin n)) 3 := by
    rw [ZMod.card, Fintype.card_fin, hdim, show n - (n - 8 * s) = 8 * s by omega]
    have h6_pos : (0 : ℤ) < 6 * (hammingBallVolume 2 n 3 : ℤ) - 6 * ((2 ^ (8 * s) : ℕ) : ℤ) := by
      have hv6 : (6 : ℤ) * (hammingBallVolume 2 n 3 : ℤ) =
          6 + 6 * (n : ℤ) + 3 * (n : ℤ) * ((n : ℤ) - 1) +
            (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
        have := congrArg (Nat.cast (R := ℤ)) (six_mul_hammingBallVolume_two_three n)
        zify [show 1 ≤ n by omega, hn_ge2] at this ⊢
        exact this
      have hn_z : (n : ℤ) = ((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) := by
        dsimp only [n]; rw [Nat.cast_mul, h2s2, Int.ofNat_sub (by omega : 1 ≤ u)]; push_cast; ring
      have h8s_z : ((2 ^ (8 * s) : ℕ) : ℤ) = (u : ℤ) ^ 8 := by exact_mod_cast h8s
      rw [hv6, hn_z, h8s_z]
      have hfac : 6 + 6 * (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1)) +
          3 * (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1)) *
            (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) - 1) +
          (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1)) *
            (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) - 1) *
            (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) - 2) - 6 * (u : ℤ) ^ 8 =
          (u : ℤ) * ((u : ℤ) - 1) * ((u : ℤ) ^ 2 + 1) *
            ((u : ℤ) ^ 5 - 8 * (u : ℤ) ^ 4 - 3 * (u : ℤ) ^ 3 - 4 * (u : ℤ) ^ 2 +
              3 * (u : ℤ) - 8) := by ring
      rw [hfac]
      have huz : (16 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu16
      exact mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by positivity))
        (poly_thm_s31_C_pos huz)
    exact Int.ofNat_lt.mp (by linarith)
  have hd_le : (C : Set (Fin n → ZMod 2)).hammingMinDist ≤ 6 :=
    hammingMinDist_le_two_mul_of_lt_hammingBallVolume C 3 hsp_C
  have hCbar_dim : Module.finrank (ZMod 2) Cbar = n - 8 * s := by
    rw [finrank_parityExtension, hdim]
  have hCbar_ge : 6 ≤ (Cbar : Set (Option (Fin n) → ZMod 2)).hammingMinDist :=
    two_mul_le_hammingMinDist_parityExtension hC_ne (t := 3) (by decide) (by omega)
  have hsp_Cbar : Fintype.card (ZMod 2) ^
      (Fintype.card (Option (Fin n)) - Module.finrank (ZMod 2) Cbar) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Option (Fin n))) 3 := by
    rw [ZMod.card, Fintype.card_option, Fintype.card_fin, hCbar_dim,
      show n + 1 - (n - 8 * s) = 8 * s + 1 by omega]
    have h6_pos : (0 : ℤ) < 6 * (hammingBallVolume 2 (n + 1) 3 : ℤ) -
        6 * ((2 ^ (8 * s + 1) : ℕ) : ℤ) := by
      have hv6 : (6 : ℤ) * (hammingBallVolume 2 (n + 1) 3 : ℤ) =
          6 + 6 * ((n + 1 : ℕ) : ℤ) + 3 * ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) +
            ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) * (((n + 1 : ℕ) : ℤ) - 2) := by
        have := congrArg (Nat.cast (R := ℤ)) (six_mul_hammingBallVolume_two_three (n + 1))
        zify [show 1 ≤ n + 1 by omega, show 2 ≤ n + 1 by omega] at this ⊢
        exact this
      have hn_z : ((n + 1 : ℕ) : ℤ) = ((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) + 1 := by
        dsimp only [n]; rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, h2s2,
          Int.ofNat_sub (by omega : 1 ≤ u)]
        push_cast; ring
      have h8s1_z : ((2 ^ (8 * s + 1) : ℕ) : ℤ) = 2 * (u : ℤ) ^ 8 := by
        rw [pow_succ, h8s]; push_cast; ring
      rw [hv6, hn_z, h8s1_z]
      have hfac : 6 + 6 * (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) + 1) +
          3 * (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) + 1) *
            (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) + 1 - 1) +
          (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) + 1) *
            (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) + 1 - 1) *
            (((u : ℤ) ^ 2 + 1) * ((u : ℤ) - 1) + 1 - 2) - 6 * (2 * (u : ℤ) ^ 8) =
          ((u : ℤ) - 1) * ((u : ℤ) ^ 2 + 1) *
            ((u : ℤ) ^ 6 - 14 * (u : ℤ) ^ 5 - 9 * (u : ℤ) ^ 4 - (u : ℤ) ^ 3 -
              11 * (u : ℤ) - 6) := by ring
      rw [hfac]
      have huz : (16 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu16
      exact mul_pos (mul_pos (by omega) (by positivity)) (poly_thm_s31_Cbar_pos huz)
    exact Int.ofNat_lt.mp (by linarith)
  have hopt := isDistanceOptimal_of_sphere_packing_bound Cbar 3 hCbar_ge hsp_Cbar
  exact ⟨hdim, hd_ge, hd_le, hCbar_dim, hopt.1, hopt.2⟩

/-- **Conjecture 4.8 (Section 4)**: for every `s ≥ 2`, `n = (2^{2s} + 1)(2^s - 1)`, and primitive
`n`-th root of unity `β` in `GF(2^{4s})`, the BCH code `C_{(2, n, 5, 1)}` has minimum Hamming
distance `5`. -/
def ConjTypeOneFiveOne : Prop :=
  ∀ (s : ℕ) (hs : 2 ≤ s) {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K],
    Fintype.card K = 2 ^ (4 * s) →
    ∀ {β : K}, IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) →
      let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
      let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
      (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5

/-- Definitional expansion of `ConjTypeOneFiveOne`. -/
theorem conjTypeOneFiveOne_def :
    ConjTypeOneFiveOne =
      (∀ (s : ℕ) (hs : 2 ≤ s) {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K],
        Fintype.card K = 2 ^ (4 * s) →
        ∀ {β : K}, IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) →
          let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
          let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
          (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5) := by rfl

/-- Equivalence characterization of `ConjTypeOneFiveOne`. -/
theorem conjTypeOneFiveOne_iff :
    ConjTypeOneFiveOne ↔
      ∀ (s : ℕ) (hs : 2 ≤ s) {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K],
        Fintype.card K = 2 ^ (4 * s) →
        ∀ {β : K}, IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) →
          let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
          let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
          (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5 := by
  rfl

/-- **Remark 4.9 (Section 4)**: if `s ≥ 2` and either `s` is odd or `4 ∣ s`, then `5 ∣ n` and
`d(C_{(2, n, 5, 1)}) = 5` by the Li–Li–Ding theorem (`thm_lld`). -/
theorem rem_typeOne_five_one {K : Type*} [Field K] [Algebra (ZMod 2) K] {s : ℕ} (hs : 2 ≤ s)
    (hdiv : Odd s ∨ 4 ∣ s) {β : K}
    (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(typeOne_n_pos (by omega)).ne'⟩
    5 ∣ n ∧ (Coding.bchCode (ZMod 2) n β 5 1 : Set (Fin n → ZMod 2)).hammingMinDist = 5 := by
  intro n inst
  have h5_mod4 : (2 : ZMod 5) ^ 4 = 1 := by decide
  have hdvd : 5 ∣ n := by
    rcases hdiv with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine dvd_mul_of_dvd_left ?_ _
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        show 2 * (2 * k + 1) = 4 * k + 2 by ring, pow_add, pow_mul, h5_mod4, one_pow, one_mul]
      decide
    · refine dvd_mul_of_dvd_right ?_ _
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow (4 * k) 2 (by decide)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_mul, h5_mod4, one_pow, sub_self]
  exact ⟨hdvd, thm_lld (F := ZMod 2) hβ (by decide) hdvd (by decide)⟩

/-- **Example 4.10 (`s = 2`)**: `C_{(2, 51, 5, 1)}` has parameters `[51, 35, 5]` and its
extended code `\overline{C_{(2, 51, 5, 1)}}` has parameters `[52, 35, 6]`. -/
theorem ex_typeOne_five_one_s2 {K : Type*} [Field K] [Algebra (ZMod 2) K] {β : K}
    (hβ : IsPrimitiveRoot β 51) :
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 51 β 5 1) = 35 ∧
    (Coding.bchCode (ZMod 2) 51 β 5 1 : Set (Fin 51 → ZMod 2)).hammingMinDist = 5 ∧
    Module.finrank (ZMod 2) (parityExtension (Coding.bchCode (ZMod 2) 51 β 5 1)) = 35 ∧
    (parityExtension (Coding.bchCode (ZMod 2) 51 β 5 1) :
      Set (Option (Fin 51) → ZMod 2)).hammingMinDist = 6 := by
  have : NeZero (51 : ℕ) := ⟨by decide⟩
  have hdim : Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 51 β 5 1) = 35 := by
    simpa using finrank_bchCode_typeOne_five_one (s := 2) (by decide) hβ
  have hdvd51 : binPolyMul 499 13731775944143 = 2 ^ 51 + 1 := by
    rw [← binMulFuel_eq 9 499 13731775944143 (by decide)]; decide
  have hbez3 : binPolyMul 38608 499 ^^^ binPolyMul 113 (2 ^ (51 / 3) + 1) = 1 := by
    rw [← binMulFuel_eq 16 38608 499 (by decide),
      ← binMulFuel_eq 7 113 (2 ^ (51 / 3) + 1) (by decide)]; decide
  have hbez17 : binPolyMul 4 499 ^^^ binPolyMul 229 (2 ^ (51 / 17) + 1) = 1 := by
    rw [← binMulFuel_eq 3 4 499 (by decide),
      ← binMulFuel_eq 8 229 (2 ^ (51 / 17) + 1) (by decide)]; decide
  have hbez : ∀ r : ℕ, r.Prime → r ∣ 51 →
      ∃ u v : ℕ, binPolyMul u 499 ^^^ binPolyMul v (2 ^ (51 / r) + 1) = 1 := by
    intro r hr h51
    have hr317 : r = 3 ∨ r = 17 := by
      have hm : r ∣ 3 * 17 := by simpa using h51
      rcases hr.dvd_mul.mp hm with h3 | h17
      · exact Or.inl ((Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hr.ne_one)
      · exact Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 17)).mp h17 |>.resolve_left hr.ne_one)
    rcases hr317 with rfl | rfl
    · exact ⟨38608, 113, hbez3⟩
    · exact ⟨4, 229, hbez17⟩
  obtain ⟨β₀, hβ₀, hβ₀_root⟩ :=
    exists_isPrimitiveRoot_of_fromBinPoly_dvd hβ (by decide : 2 ≤ 499) hdvd51 hbez
  have hlem1 := (lem_sec3_of_two_le (s := 2) (by decide)).2 1 odd_one (by decide) (by decide)
  have hlem3 := (lem_sec3_of_two_le (s := 2) (by decide)).2 3 (by decide) (by decide) (by decide)
  have hint1 : IsIntegral (ZMod 2) β₀ :=
    ⟨X ^ 51 - 1, monic_X_pow_sub_C 1 (by decide), by simp [hβ₀.pow_eq_one]⟩
  have hdeg1 : (minpoly (ZMod 2) β₀).natDegree = 8 := by
    have h := ZMod.natDegree_minpoly_pow_val_eq_card_of_isPrimitiveRoot (ZMod 2) hβ₀ (1 : ZMod 51)
    rw [show (1 : ZMod 51).val = 1 by decide, pow_one, ZMod.card 2] at h
    exact h.trans (by simpa using hlem1.2)
  have hm1 : minpoly (ZMod 2) β₀ = fromBinPoly 499 :=
    minpoly_eq_fromBinPoly hint1 (by decide) (by decide) hβ₀_root hdeg1
  have hmul3 : binPolyMul 499 112759 = binPolyExpand 3 471 := by
    rw [← binMulFuel_eq 9 499 112759 (by decide), ← binExpandFuel_eq 9 3 471 (by decide)]; decide
  have hdvd3 : fromBinPoly 499 ∣ (fromBinPoly 471).comp (Polynomial.X ^ 3) := by
    rw [← fromBinPoly_expand]; exact fromBinPoly_dvd_of_mul_eq hmul3
  have hβ₀3_root : Polynomial.aeval (β₀ ^ 3) (fromBinPoly 471) = 0 := by
    obtain ⟨q, hq⟩ := hdvd3
    have hev := congrArg (Polynomial.aeval β₀) hq
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, map_mul, hβ₀_root, zero_mul] at hev
    exact hev
  have hint3 : IsIntegral (ZMod 2) (β₀ ^ 3) := hint1.pow 3
  have hdeg3 : (minpoly (ZMod 2) (β₀ ^ 3)).natDegree = 8 := by
    have h := ZMod.natDegree_minpoly_pow_val_eq_card_of_isPrimitiveRoot (ZMod 2) hβ₀ (3 : ZMod 51)
    rw [show (3 : ZMod 51).val = 3 by decide, ZMod.card 2] at h
    exact h.trans (by simpa using hlem3.2)
  have hm3 : minpoly (ZMod 2) (β₀ ^ 3) = fromBinPoly 471 :=
    minpoly_eq_fromBinPoly hint3 (by decide) (by decide) hβ₀3_root hdeg3
  have hmul_g : binPolyMul 499 471 = 93353 := by
    rw [← binMulFuel_eq 9 499 471 (by decide)]; decide
  have hg_eq : Coding.bchGenPoly (ZMod 2) 51 β₀ 5 1 = fromBinPoly 93353 := by
    have hgen := bchGenPoly_typeOne_five_one (s := 2) (by decide) hβ₀
    change Coding.bchGenPoly (ZMod 2) 51 β₀ 5 1 =
      minpoly (ZMod 2) β₀ * minpoly (ZMod 2) (β₀ ^ 3) at hgen
    rw [hgen, hm1, hm3, ← fromBinPoly_mul, hmul_g]
  have hmul_cw : binPolyMul 93353 401450401 = 17600778076169 := by
    rw [← binMulFuel_eq 17 93353 401450401 (by decide)]; decide
  have hcw_dvd : fromBinPoly 93353 ∣ fromBinPoly 17600778076169 :=
    fromBinPoly_dvd_of_mul_eq hmul_cw
  have hcw_deg : (fromBinPoly 17600778076169).degree < (51 : WithBot ℕ) :=
    degree_fromBinPoly_lt (by decide)
  let c : Fin 51 → ZMod 2 := polyToCodeword 51 (fromBinPoly 17600778076169)
  have hc_mem : c ∈ Coding.bchCode (ZMod 2) 51 β₀ 5 1 := by
    rw [Coding.bchCode_def]
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hcw_deg (hg_eq ▸ hcw_dvd)
  have hc_wt : hammingNorm c = 5 := by rw [hammingNorm_polyToCodeword_fromBinPoly]; decide
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hc_wt; omega
  have hd_le0 :
      (Coding.bchCode (ZMod 2) 51 β₀ 5 1 : Set (Fin 51 → ZMod 2)).hammingMinDist ≤ 5 := by
    simpa [hc_wt] using
      Set.hammingMinDist_le_hammingNorm
        (Coding.bchCode (ZMod 2) 51 β₀ 5 1).zero_mem hc_mem hc_ne
  have hd_eq0 :
      (Coding.bchCode (ZMod 2) 51 β₀ 5 1 : Set (Fin 51 → ZMod 2)).hammingMinDist = 5 := by
    have hge0 :
        5 ≤ (Coding.bchCode (ZMod 2) 51 β₀ 5 1 : Set (Fin 51 → ZMod 2)).hammingMinDist := by
      simpa using five_le_hammingMinDist_bchCode_typeOne_five_one (s := 2) (by decide) hβ₀
    exact le_antisymm hd_le0 hge0
  have hd_eq : (Coding.bchCode (ZMod 2) 51 β 5 1 : Set (Fin 51 → ZMod 2)).hammingMinDist = 5 :=
    (hammingMinDist_bchCode_eq_of_isPrimitiveRoot (F := ZMod 2) hβ hβ₀ 5 1).trans hd_eq0
  have hCbar_dist : (parityExtension (Coding.bchCode (ZMod 2) 51 β 5 1) :
      Set (Option (Fin 51) → ZMod 2)).hammingMinDist = 6 := by
    rw [hammingMinDist_parityExtension_eq_add_one_of_odd (by rw [hd_eq]; decide), hd_eq]
  exact ⟨hdim, hd_eq, by rw [finrank_parityExtension, hdim], hCbar_dist⟩

/-- Concrete `GaloisField 2 8` witness for Example 4.10 (`s = 2`, `[51, 35, 5]` / `[52, 35, 6]`).
-/
theorem exists_ex_typeOne_five_one_s2_galoisField :
    ∃ β : GaloisField 2 8, IsPrimitiveRoot β 51 ∧
      Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 51 β 5 1) = 35 ∧
      (Coding.bchCode (ZMod 2) 51 β 5 1 : Set (Fin 51 → ZMod 2)).hammingMinDist = 5 ∧
      Module.finrank (ZMod 2) (parityExtension (Coding.bchCode (ZMod 2) 51 β 5 1)) = 35 ∧
      (parityExtension (Coding.bchCode (ZMod 2) 51 β 5 1) :
        Set (Option (Fin 51) → ZMod 2)).hammingMinDist = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeOne_galoisField (s := 2) (by decide)
  exact ⟨β, hβ, ex_typeOne_five_one_s2 hβ⟩

/-- **Example 4.11 (`s = 3`)**: `C_{(2, 455, 5, 1)}` has parameters `[455, 431, 5]` and its
extended code `\overline{C_{(2, 455, 5, 1)}}` has parameters `[456, 431, 6]`. -/
theorem ex_typeOne_five_one_s3 {K : Type*} [Field K] [Algebra (ZMod 2) K] {β : K}
    (hβ : IsPrimitiveRoot β 455) :
    Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 455 β 5 1) = 431 ∧
    (Coding.bchCode (ZMod 2) 455 β 5 1 : Set (Fin 455 → ZMod 2)).hammingMinDist = 5 ∧
    Module.finrank (ZMod 2) (parityExtension (Coding.bchCode (ZMod 2) 455 β 5 1)) = 431 ∧
    (parityExtension (Coding.bchCode (ZMod 2) 455 β 5 1) :
      Set (Option (Fin 455) → ZMod 2)).hammingMinDist = 6 := by
  have hdim : Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 455 β 5 1) = 431 := by
    simpa using finrank_bchCode_typeOne_five_one (s := 3) (by decide) hβ
  have hd_eq :
      (Coding.bchCode (ZMod 2) 455 β 5 1 : Set (Fin 455 → ZMod 2)).hammingMinDist = 5 := by
    have hrem := rem_typeOne_five_one (s := 3) (by decide) (Or.inl (by decide)) (by simpa using hβ)
    simpa using hrem.2
  have hCbar_dist : (parityExtension (Coding.bchCode (ZMod 2) 455 β 5 1) :
      Set (Option (Fin 455) → ZMod 2)).hammingMinDist = 6 := by
    rw [hammingMinDist_parityExtension_eq_add_one_of_odd (by rw [hd_eq]; decide), hd_eq]
  exact ⟨hdim, hd_eq, by rw [finrank_parityExtension, hdim], hCbar_dist⟩

/-- Concrete `GaloisField 2 12` witness for Example 4.11 (`s = 3`, `[455, 431, 5]` /
`[456, 431, 6]`). -/
theorem exists_ex_typeOne_five_one_s3_galoisField :
    ∃ β : GaloisField 2 12, IsPrimitiveRoot β 455 ∧
      Module.finrank (ZMod 2) (Coding.bchCode (ZMod 2) 455 β 5 1) = 431 ∧
      (Coding.bchCode (ZMod 2) 455 β 5 1 : Set (Fin 455 → ZMod 2)).hammingMinDist = 5 ∧
      Module.finrank (ZMod 2) (parityExtension (Coding.bchCode (ZMod 2) 455 β 5 1)) = 431 ∧
      (parityExtension (Coding.bchCode (ZMod 2) 455 β 5 1) :
        Set (Option (Fin 455) → ZMod 2)).hammingMinDist = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_typeOne_galoisField (s := 3) (by decide)
  exact ⟨β, hβ, ex_typeOne_five_one_s3 hβ⟩

end TypeOneFiveOne

end Papers.arxiv_2510_22259

