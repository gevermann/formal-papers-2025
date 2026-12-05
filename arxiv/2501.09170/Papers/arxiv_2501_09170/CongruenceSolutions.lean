module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Solutions to `x ^ 2 + x + 1 ≡ 0 (mod n)`

This module formalizes Fact 4.3 (`fact-product`) and Lemma 7.1 (`lem-pMustBe3`) of Linda Green,
Yadunand Sreelesh, and Saanvi Arora, "Enumeration formulas for (3, 6)-fullerenes"
(`arXiv:2501.09170v3`), proving from first principles (rather than assuming as an external fact)
the prime-factorization formula for `omega n`:

- `omega`: arithmetic function counting solutions in `ZMod n` to `x ^ 2 + x + 1 = 0` for
  `n ≥ 1` (with `omega 0 = 0`), proved multiplicative via the Chinese Remainder Theorem.
- `exists_root_and_deriv_zero_iff` (Lemma 7.1, `lem-pMustBe3`): common roots of `x^2 + x + 1`
  and `2x + 1` modulo `n` exist iff `n = 3` or `n = 1`.
- `omega_eq_zero_of_prime_mod_three_eq_two`, `omega_eq_zero_of_nine_dvd`, `omega_eq_two_pow`,
  `omega_fact_product` (Fact 4.3, `fact-product`): complete prime-factorization formula for
  `omega n` via Hensel lifting and quadratic reciprocity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2501_09170

/-! ### Solution-Counting Arithmetic Function `Ω` -/

/-- For a positive integer `n`, `omega n` is the number of solutions `x : ZMod n` to
`x ^ 2 + x + 1 = 0`, extended by `omega 0 = 0`. -/
noncomputable def omega : ArithmeticFunction ℕ where
  toFun n :=
    if h : n = 0 then 0
    else
      have : NeZero n := ⟨h⟩
      (Finset.univ.filter fun x : ZMod n ↦ x ^ 2 + x + 1 = 0).card
  map_zero' := by simp

/-- Definition of `omega n` for `[NeZero n]`. -/
theorem omega_def (n : ℕ) [NeZero n] :
    omega n = (Finset.univ.filter fun x : ZMod n ↦ x ^ 2 + x + 1 = 0).card := by
  change (if h : n = 0 then 0 else _) = _
  split_ifs with h
  · exact absurd h (NeZero.ne n)
  · rfl

/-- Evaluation of `omega n` for nonzero `n`. -/
@[simp]
theorem omega_apply_neZero (n : ℕ) [NeZero n] :
    omega n = (Finset.univ.filter fun x : ZMod n ↦ x ^ 2 + x + 1 = 0).card :=
  omega_def n

/-- Base case `Ω(1) = 1`. -/
theorem omega_one : omega 1 = 1 := by
  rw [omega_apply_neZero]
  decide

/-- For `n ≥ 1`, `omega n` agrees with the count of `g ∈ {0, ..., n - 1}` satisfying
`(g ^ 2 + g + 1) % n = 0`. -/
theorem omega_eq_card_range (n : ℕ) (hn : 1 ≤ n) :
    omega n = ((Finset.range n).filter fun g : ℕ ↦ (g ^ 2 + g + 1) % n = 0).card := by
  have : NeZero n := ⟨by omega⟩
  rw [omega_apply_neZero]
  refine Finset.card_bij (fun (x : ZMod n) _ ↦ x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩
    have hcast : ((x.val ^ 2 + x.val + 1 : ℕ) : ZMod n) = 0 := by
      push_cast
      simpa [ZMod.natCast_zmod_val] using hx
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ n).mp hcast)
  · intro x _ y _ hxy
    exact ZMod.val_injective n hxy
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_range] at hg
    refine ⟨(g : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      ZMod.val_natCast_of_lt hg.1⟩
    have hdvd : n ∣ g ^ 2 + g + 1 := Nat.dvd_of_mod_eq_zero hg.2
    have hcast : ((g ^ 2 + g + 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ n).mpr hdvd
    push_cast at hcast
    exact hcast

/-! ### Common Roots of `x ^ 2 + x + 1` and `2 * x + 1` -/

/-- For a positive integer `n`, there exists an integer `v` such that
`v ^ 2 + v + 1 ≡ 0 (mod n)` and `2 * v + 1 ≡ 0 (mod n)` if and only if `n = 3` or `n = 1`. -/
theorem exists_root_and_deriv_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ v : ℤ, (v ^ 2 + v + 1) % n = 0 ∧ (2 * v + 1) % n = 0) ↔ n = 3 ∨ n = 1 := by
  constructor
  · rintro ⟨v, hv1, hv2⟩
    obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero hv2
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hv1
    have hid : (n : ℤ) * (4 * q - (n : ℤ) * r ^ 2) = 3 := by
      have h4 : 4 * (v ^ 2 + v + 1) = (2 * v + 1) ^ 2 + 3 := by ring
      rw [hq, hr] at h4
      linear_combination h4
    have hdvdZ : (n : ℤ) ∣ 3 := ⟨4 * q - (n : ℤ) * r ^ 2, hid.symm⟩
    have hdvd : n ∣ 3 := Int.ofNat_dvd.mp hdvdZ
    have hle : n ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    interval_cases n
    · right; rfl
    · exfalso; norm_num at hdvd
    · left; rfl
  · rintro (rfl | rfl)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩

/-- For a prime `p ≠ 3`, any integer root of `v ^ 2 + v + 1 ≡ 0 (mod p)` satisfies
`¬ (p : ℤ) ∣ 2 * v + 1`. -/
private lemma not_prime_dvd_two_mul_add_one {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {v : ℤ}
    (hv : (p : ℤ) ∣ v ^ 2 + v + 1) : ¬ ((p : ℤ) ∣ 2 * v + 1) := by
  intro hdvd
  have hiff := (exists_root_and_deriv_zero_iff hp.one_lt.le).mp
    ⟨v, Int.emod_eq_zero_of_dvd hv, Int.emod_eq_zero_of_dvd hdvd⟩
  rcases hiff with rfl | rfl
  · exact hp3 rfl
  · exact hp.ne_one rfl

/-- In `ZMod p` for a prime `p ≠ 3`, a root of `x ^ 2 + x + 1 = 0` satisfies `2 * x + 1 ≠ 0`. -/
private lemma two_mul_add_one_ne_zero_of_root {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {x : ZMod p}
    (hx : x ^ 2 + x + 1 = 0) : 2 * x + 1 ≠ 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro h2
  have hv1 : ((p : ℤ) ∣ (x.val : ℤ) ^ 2 + (x.val : ℤ) + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hx
  have hv2 : ((p : ℤ) ∣ 2 * (x.val : ℤ) + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [ZMod.natCast_zmod_val] using h2
  exact not_prime_dvd_two_mul_add_one hp hp3 hv1 hv2

/-! ### Solution Counts Modulo Prime Powers -/

/-- The congruence `x ^ 2 + x + 1 ≡ 0 (mod 3)` has uniquely the solution `x = 1`. -/
theorem omega_three_one : omega 3 = 1 := by
  rw [omega_apply_neZero]
  decide

/-- The congruence `x ^ 2 + x + 1 ≡ 0 (mod 3 ^ l)` has no solutions when `l > 1`. -/
theorem omega_three_pow_of_one_lt {l : ℕ} (hl : 1 < l) : omega (3 ^ l) = 0 := by
  have : NeZero (3 ^ l) := ⟨pow_ne_zero l (by norm_num)⟩
  rw [omega_apply_neZero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have hdvd_pl : ((3 ^ l : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 + (x.val : ℤ) + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hx
  have h9dvd_pl : (9 : ℤ) ∣ ((3 ^ l : ℕ) : ℤ) := by
    exact_mod_cast (show 3 ^ 2 ∣ 3 ^ l from pow_dvd_pow 3 hl)
  have h9dvd : (9 : ℤ) ∣ (x.val : ℤ) ^ 2 + (x.val : ℤ) + 1 := dvd_trans h9dvd_pl hdvd_pl
  have h3dvd : (3 : ℤ) ∣ (x.val : ℤ) ^ 2 + (x.val : ℤ) + 1 :=
    dvd_trans (by norm_num : (3 : ℤ) ∣ 9) h9dvd
  set v : ℤ := (x.val : ℤ)
  have hmod3 : v % 3 = 1 := by
    have h012 : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
    have hrem : (v ^ 2 + v + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd h3dvd
    rcases h012 with h0 | h1 | h2
    · exfalso
      have : (v ^ 2 + v + 1) % 3 = 1 := by
        have hv0 : v = 3 * (v / 3) := by omega
        rw [hv0]; ring_nf; omega
      omega
    · exact h1
    · exfalso
      have : (v ^ 2 + v + 1) % 3 = 1 := by
        have hv2 : v = 3 * (v / 3) + 2 := by omega
        rw [hv2]; ring_nf; omega
      omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v = 3 * k + 1 := ⟨v / 3, by omega⟩
  rw [hk] at h9dvd
  have hid : (3 * k + 1) ^ 2 + (3 * k + 1) + 1 = 9 * (k ^ 2 + k) + 3 := by ring
  rw [hid] at h9dvd
  have h93 : (9 : ℤ) ∣ 3 := (dvd_add_right ⟨k ^ 2 + k, rfl⟩).mp h9dvd
  norm_num at h93

/-- For a prime `p ≠ 3` and `l ≥ 1`, `x ^ 2 + x + 1 ≡ 0 (mod p ^ l)` has either `0` or `2`
solutions. -/
theorem omega_prime_pow_zero_or_two {p l : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hl : 1 ≤ l) :
    omega (p ^ l) = 0 ∨ omega (p ^ l) = 2 := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [omega_apply_neZero]
  set S := Finset.univ.filter fun x : ZMod (p ^ l) ↦ x ^ 2 + x + 1 = 0
  rcases S.eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · left; exact Finset.card_eq_zero.mpr hemp
  right
  have hx0 : x ^ 2 + x + 1 = 0 := (Finset.mem_filter.mp hx).2
  have hconj0 : (-x - 1) ^ 2 + (-x - 1) + 1 = 0 := by linear_combination hx0
  have hne : x ≠ -x - 1 := by
    intro heq
    have h2x : 2 * x + 1 = 0 := by linear_combination heq
    let φ : ZMod (p ^ l) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
    have hx_p : φ x ^ 2 + φ x + 1 = 0 := by
      have h := congr_arg φ hx0
      simpa only [map_add, map_pow, map_one, map_zero] using h
    have h2x_p : 2 * φ x + 1 = 0 := by
      have h := congr_arg φ h2x
      simpa only [map_add, map_mul, map_ofNat, map_one, map_zero] using h
    exact two_mul_add_one_ne_zero_of_root hp hp3 hx_p h2x_p
  have hS_eq : S = {x, -x - 1} := by
    ext y
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hy0 ↦ ?_, ?_⟩
    · set v : ℤ := (x.val : ℤ)
      set w : ℤ := (y.val : ℤ)
      have hv_dvd : ((p ^ l : ℕ) : ℤ) ∣ v ^ 2 + v + 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [v, ZMod.natCast_zmod_val] using hx0
      have hw_dvd : ((p ^ l : ℕ) : ℤ) ∣ w ^ 2 + w + 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [w, ZMod.natCast_zmod_val] using hy0
      have hprod_dvd : ((p : ℤ) ^ l) ∣ (w - v) * (w + v + 1) := by
        have hdiff : (w - v) * (w + v + 1) = (w ^ 2 + w + 1) - (v ^ 2 + v + 1) := by ring
        rw [hdiff]
        exact_mod_cast dvd_sub hw_dvd hv_dvd
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_dvd_v : (p : ℤ) ∣ v ^ 2 + v + 1 :=
        dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : l ≠ 0)) hv_dvd
      have hnot_both : ¬ ((p : ℤ) ∣ w - v ∧ (p : ℤ) ∣ w + v + 1) := by
        rintro ⟨h1, h2⟩
        have hsum : (p : ℤ) ∣ 2 * v + 1 := by
          have : 2 * v + 1 = (w + v + 1) - (w - v) := by ring
          rw [this]
          exact dvd_sub h2 h1
        exact not_prime_dvd_two_mul_add_one hp hp3 hp_dvd_v hsum
      by_cases h1 : (p : ℤ) ∣ w - v
      · have h2 : ¬ ((p : ℤ) ∣ w + v + 1) := fun h2 ↦ hnot_both ⟨h1, h2⟩
        have hcop : IsCoprime ((p : ℤ) ^ l) (w + v + 1) :=
          ((hpZ.coprime_iff_not_dvd).mpr h2).pow_left
        have hdvd1 : ((p ^ l : ℕ) : ℤ) ∣ w - v := by
          exact_mod_cast hcop.dvd_of_dvd_mul_right hprod_dvd
        left
        have hcast : ((w - v : ℤ) : ZMod (p ^ l)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
        push_cast at hcast
        simp only [v, w, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
        exact sub_eq_zero.mp hcast
      · have hcop : IsCoprime ((p : ℤ) ^ l) (w - v) :=
          ((hpZ.coprime_iff_not_dvd).mpr h1).pow_left
        have hdvd2 : ((p ^ l : ℕ) : ℤ) ∣ w + v + 1 := by
          exact_mod_cast hcop.dvd_of_dvd_mul_left hprod_dvd
        right
        have hcast : ((w + v + 1 : ℤ) : ZMod (p ^ l)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2
        push_cast at hcast
        simp only [v, w, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
        linear_combination hcast
    · rintro (rfl | rfl)
      · exact hx0
      · exact hconj0
  rw [hS_eq, Finset.card_pair hne]

/-! ### Multiplicativity of `omega` via the Chinese Remainder Theorem -/

/-- The solution-counting function `omega` is multiplicative. -/
theorem omega_isMultiplicative : omega.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨omega_one, ?_⟩
  intro m n hm hn hcop
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [omega_apply_neZero, omega_apply_neZero, omega_apply_neZero, ← Finset.card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun (x : ZMod (m * n)) _ ↦ e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have he : e x ^ 2 + e x + 1 = 0 := by
      have h := congr_arg e hx
      simpa only [map_add, map_pow, map_one, map_zero] using h
    have he1 : (e x).1 ^ 2 + (e x).1 + 1 = 0 := congr_arg Prod.fst he
    have he2 : (e x).2 ^ 2 + (e x).2 + 1 = 0 := congr_arg Prod.snd he
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2⟩⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro yz hyz
    obtain ⟨hy, hz⟩ := Finset.mem_product.mp hyz
    have hy0 : yz.1 ^ 2 + yz.1 + 1 = 0 := (Finset.mem_filter.mp hy).2
    have hz0 : yz.2 ^ 2 + yz.2 + 1 = 0 := (Finset.mem_filter.mp hz).2
    refine ⟨e.symm yz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply yz⟩
    apply e.injective
    simp only [map_add, map_pow, map_one, map_zero, e.apply_symm_apply]
    exact Prod.ext hy0 hz0

/-! ### Hensel Lifting for Prime Powers -/

/-- For a prime `p ≠ 3` and `k ≥ 1`, `x ^ 2 + x + 1 ≡ 0 (mod p ^ k)` has a solution if and
only if `x ^ 2 + x + 1 ≡ 0 (mod p)` has a solution, proved by explicit induction
`x_{k+1} = p ^ k * m + x_k`. -/
theorem omega_prime_pow_pos_iff {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hk : 1 ≤ k) :
    0 < omega (p ^ k) ↔ 0 < omega p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hiff_root : ∀ (m : ℕ) [NeZero m],
      0 < omega m ↔ ∃ x : ZMod m, x ^ 2 + x + 1 = 0 := by
    intro m _
    rw [omega_apply_neZero, Finset.card_pos]
    simp only [Finset.filter_nonempty_iff, Finset.mem_univ, true_and]
  have hpk_ne : ∀ j : ℕ, NeZero (p ^ j) := fun j ↦ ⟨pow_ne_zero j hp.ne_zero⟩
  have h_lift :
      (∃ x : ZMod (p ^ k), x ^ 2 + x + 1 = 0) ↔ ∃ x : ZMod p, x ^ 2 + x + 1 = 0 := by
    constructor
    · rintro ⟨x, hx⟩
      have : NeZero (p ^ k) := hpk_ne k
      let φ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
      refine ⟨φ x, ?_⟩
      have h := congr_arg φ hx
      simpa only [map_add, map_pow, map_one, map_zero] using h
    · intro hbase
      induction k, hk using Nat.le_induction with
      | base =>
        rw [pow_one]
        exact hbase
      | succ d hd ih =>
        have : NeZero (p ^ d) := hpk_ne d
        have : NeZero (p ^ (d + 1)) := hpk_ne (d + 1)
        obtain ⟨xd, hxd⟩ := ih
        set v : ℤ := (xd.val : ℤ)
        have hdvd_pd : ((p ^ d : ℕ) : ℤ) ∣ v ^ 2 + v + 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simpa [v, ZMod.natCast_zmod_val] using hxd
        obtain ⟨j, hj⟩ : ∃ j : ℤ, v ^ 2 + v + 1 = j * (p : ℤ) ^ d := by
          obtain ⟨j, hj⟩ := hdvd_pd
          exact ⟨j, by push_cast at hj; linarith⟩
        have hp_dvd_v : (p : ℤ) ∣ v ^ 2 + v + 1 :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : d ≠ 0)) hdvd_pd
        have hnot_dvd : ¬ ((p : ℤ) ∣ 2 * v + 1) := not_prime_dvd_two_mul_add_one hp hp3 hp_dvd_v
        have : Fact p.Prime := ⟨hp⟩
        have hunit : ((2 * v + 1 : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          exact hnot_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
        let m₀ : ZMod p := -(j : ZMod p) * ((2 * v + 1 : ℤ) : ZMod p)⁻¹
        have hm₀ : m₀ * ((2 * v + 1 : ℤ) : ZMod p) + (j : ZMod p) = 0 := by
          have hstep : m₀ * ((2 * v + 1 : ℤ) : ZMod p) =
              -(j : ZMod p) * (((2 * v + 1 : ℤ) : ZMod p)⁻¹ * ((2 * v + 1 : ℤ) : ZMod p)) := by
            dsimp [m₀]
            ring
          rw [hstep, inv_mul_cancel₀ hunit]
          ring
        set m : ℤ := (m₀.val : ℤ)
        have hm_dvd : (p : ℤ) ∣ m * (2 * v + 1) + j := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simpa [m, ZMod.natCast_zmod_val] using hm₀
        set w : ℤ := (p : ℤ) ^ d * m + v
        have hw_dvd : ((p ^ (d + 1) : ℕ) : ℤ) ∣ w ^ 2 + w + 1 := by
          have hexp : w ^ 2 + w + 1 =
              (p : ℤ) ^ (2 * d) * m ^ 2 + (p : ℤ) ^ d * (m * (2 * v + 1) + j) := by
            dsimp [w]
            linear_combination hj
          push_cast
          rw [hexp]
          refine dvd_add ?_ ?_
          · exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
          · rw [pow_succ]
            exact mul_dvd_mul_left ((p : ℤ) ^ d) hm_dvd
        refine ⟨(w : ZMod (p ^ (d + 1))), ?_⟩
        have hcast : ((w ^ 2 + w + 1 : ℤ) : ZMod (p ^ (d + 1))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hw_dvd
        push_cast at hcast
        exact hcast
  have : NeZero (p ^ k) := hpk_ne k
  rw [hiff_root (p ^ k), hiff_root p]
  exact h_lift

/-- For a prime `p ≠ 3` and `k ≥ 1`, `x ^ 2 + x + 1 ≡ 0 (mod p ^ k)` has no solutions if and
only if `x ^ 2 + x + 1 ≡ 0 (mod p)` has no solutions. -/
theorem omega_prime_pow_eq_zero_iff {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hk : 1 ≤ k) :
    omega (p ^ k) = 0 ↔ omega p = 0 := by
  have h := omega_prime_pow_pos_iff hp hp3 hk
  omega

/-! ### Completing the Square and Quadratic Reciprocity -/

/-- Completing-the-square equivalence modulo `n`: when `Nat.Coprime n (4 * a).natAbs`,
`a * x ^ 2 + b * x + c ≡ 0 (mod n)` iff `(2 * a * x + b) ^ 2 ≡ b ^ 2 - 4 * a * c (mod n)`. -/
theorem quad_eq_zero_iff_sq_eq {n : ℕ} {a b c : ℤ}
    (hcop : Nat.Coprime n (4 * a).natAbs) (x : ZMod n) :
    (a : ZMod n) * x ^ 2 + (b : ZMod n) * x + (c : ZMod n) = 0 ↔
      (2 * (a : ZMod n) * x + (b : ZMod n)) ^ 2 =
        (b : ZMod n) ^ 2 - 4 * (a : ZMod n) * (c : ZMod n) := by
  have hu_abs : IsUnit (((4 * a).natAbs : ℕ) : ZMod n) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop.symm
  have hu : IsUnit (4 * (a : ZMod n)) := by
    rcases Int.natAbs_eq (4 * a) with h | h
    · have hc : (((4 * a).natAbs : ℕ) : ZMod n) = 4 * (a : ZMod n) := by
        have := congr_arg (Int.cast : ℤ → ZMod n) h.symm
        simpa using this
      rwa [hc] at hu_abs
    · have hc : (((4 * a).natAbs : ℕ) : ZMod n) = -(4 * (a : ZMod n)) := by
        have := congr_arg (Int.cast : ℤ → ZMod n) h.symm
        simpa [neg_eq_iff_eq_neg] using this
      rw [hc] at hu_abs
      obtain ⟨u, hu_eq⟩ := hu_abs
      refine ⟨-u, ?_⟩
      push_cast
      rw [hu_eq]
      ring
  have hid : (2 * (a : ZMod n) * x + (b : ZMod n)) ^ 2 -
      ((b : ZMod n) ^ 2 - 4 * (a : ZMod n) * (c : ZMod n)) =
      (4 * (a : ZMod n)) * ((a : ZMod n) * x ^ 2 + (b : ZMod n) * x + (c : ZMod n)) := by
    ring
  rw [← sub_eq_zero (a := (2 * (a : ZMod n) * x + (b : ZMod n)) ^ 2), hid,
    hu.mul_right_eq_zero]

private lemma legendreSym_three_two_ne_one : legendreSym 3 2 ≠ 1 := by
  intro hleg
  have hsq : IsSquare ((2 : ℤ) : ZMod 3) := (legendreSym.eq_one_iff 3 (by decide)).mp hleg
  rcases hsq with ⟨y, hy⟩
  fin_cases y <;> revert hy <;> decide

/-- For a prime `p ≠ 3` and `l ≥ 1`, `x ^ 2 + x + 1 ≡ 0 (mod p ^ l)` has solutions if and only
if `p % 3 = 1`. -/
theorem omega_prime_pow_pos_iff_mod_three {p l : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hl : 1 ≤ l) :
    0 < omega (p ^ l) ↔ p % 3 = 1 := by
  rw [omega_prime_pow_pos_iff hp hp3 hl]
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [omega_apply_neZero, Finset.card_pos]
  simp only [Finset.filter_nonempty_iff, Finset.mem_univ, true_and]
  by_cases hp2 : p = 2
  · subst hp2
    constructor
    · rintro ⟨x, hx⟩
      fin_cases x <;> revert hx <;> decide
    · intro h; omega
  have hcop4 : Nat.Coprime p (4 * (1 : ℤ)).natAbs := by
    change Nat.Coprime p 4
    have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right 2
  have : Fact p.Prime := ⟨hp⟩
  have hsq_iff : (∃ x : ZMod p, x ^ 2 + x + 1 = 0) ↔ IsSquare (-3 : ZMod p) := by
    constructor
    · rintro ⟨x, hx⟩
      have hx' : ((1 : ℤ) : ZMod p) * x ^ 2 + ((1 : ℤ) : ZMod p) * x + ((1 : ℤ) : ZMod p) = 0 := by
        simpa using hx
      have hsq := (quad_eq_zero_iff_sq_eq hcop4 x).mp hx'
      refine ⟨2 * x + 1, ?_⟩
      calc
        (-3 : ZMod p) = ((1 : ℤ) : ZMod p) ^ 2 - 4 * ((1 : ℤ) : ZMod p) * ((1 : ℤ) : ZMod p) := by
          norm_num
        _ = (2 * ((1 : ℤ) : ZMod p) * x + ((1 : ℤ) : ZMod p)) ^ 2 := hsq.symm
        _ = (2 * x + 1) * (2 * x + 1) := by ring
    · rintro ⟨y, hy⟩
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_cast at h0)
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) this
        have := hp.two_le
        omega
      refine ⟨(y - 1) * (2 : ZMod p)⁻¹, ?_⟩
      have hlin : 2 * ((y - 1) * (2 : ZMod p)⁻¹) + 1 = y := by
        rw [mul_left_comm, mul_inv_cancel₀ h2ne]
        ring
      have hsq : (2 * ((1 : ℤ) : ZMod p) * ((y - 1) * (2 : ZMod p)⁻¹) + ((1 : ℤ) : ZMod p)) ^ 2 =
          ((1 : ℤ) : ZMod p) ^ 2 - 4 * ((1 : ℤ) : ZMod p) * ((1 : ℤ) : ZMod p) := by
        calc
          (2 * ((1 : ℤ) : ZMod p) * ((y - 1) * (2 : ZMod p)⁻¹) + ((1 : ℤ) : ZMod p)) ^ 2
              = (2 * ((y - 1) * (2 : ZMod p)⁻¹) + 1) ^ 2 := by ring
          _ = y ^ 2 := by rw [hlin]
          _ = y * y := sq y
          _ = -3 := hy.symm
          _ = ((1 : ℤ) : ZMod p) ^ 2 - 4 * ((1 : ℤ) : ZMod p) * ((1 : ℤ) : ZMod p) := by norm_num
      simpa using (quad_eq_zero_iff_sq_eq hcop4 ((y - 1) * (2 : ZMod p)⁻¹)).mpr hsq
  rw [hsq_iff]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hneg3_ne : ((-3 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ -3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hdvdN : p ∣ 3 := Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvdN
    have := hp.two_le
    omega
  have hp_mod3_ne : ((p : ℤ) : ZMod 3) ≠ 0 := by
    intro h0
    have hdvd : (3 : ℤ) ∣ (p : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hdvdN : 3 ∣ p := Int.ofNat_dvd.mp hdvd
    rcases hp.eq_one_or_self_of_dvd 3 hdvdN with h | h
    · omega
    · exact hp3 h.symm
  have hleg_eq : legendreSym p (-3) = legendreSym 3 p := by
    have h1 : legendreSym p (-3) = legendreSym p (-1 * 3) := by norm_num
    rw [h1, legendreSym.mul, legendreSym.at_neg_one hp2,
      ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr hp2)]
    have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (3 : ℕ) ≠ 2) hp3
    have h32 : 3 / 2 = 1 := by norm_num
    rw [h32, mul_one] at hqr
    have hqr' : legendreSym 3 (p : ℤ) * legendreSym p 3 = (-1 : ℤ) ^ (p / 2) := by
      simpa using hqr
    have hsq3 : legendreSym 3 (p : ℤ) ^ 2 = 1 := legendreSym.sq_one 3 hp_mod3_ne
    have hsign : ((-1 : ℤ) ^ (p / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc
      ((-1 : ℤ) ^ (p / 2)) * legendreSym p 3
          = ((-1 : ℤ) ^ (p / 2)) * (legendreSym 3 (p : ℤ) ^ 2 * legendreSym p 3) := by
              rw [hsq3, one_mul]
      _ = ((-1 : ℤ) ^ (p / 2)) *
            (legendreSym 3 (p : ℤ) * (legendreSym 3 (p : ℤ) * legendreSym p 3)) := by ring
      _ = ((-1 : ℤ) ^ (p / 2)) * (legendreSym 3 (p : ℤ) * (-1 : ℤ) ^ (p / 2)) := by rw [hqr']
      _ = ((-1 : ℤ) ^ (p / 2)) ^ 2 * legendreSym 3 (p : ℤ) := by ring
      _ = legendreSym 3 (p : ℤ) := by rw [hsign, one_mul]
  have hcast3 : ((-3 : ℤ) : ZMod p) = (-3 : ZMod p) := by norm_cast
  rw [← hcast3, ← legendreSym.eq_one_iff p hneg3_ne, hleg_eq, legendreSym.mod]
  have hmod_cast : ((p : ℤ) % (3 : ℕ)) = ((p % 3 : ℕ) : ℤ) := by
    exact_mod_cast (Int.natCast_mod p 3).symm
  rw [hmod_cast]
  have hp_cases : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · exact hp3 h.symm
    omega
  rcases hp_cases with h1 | h2
  · rw [h1]
    simp
  · rw [h2]
    exact ⟨fun hleg ↦ absurd hleg legendreSym_three_two_ne_one, fun h12 ↦ by omega⟩

/-! ### Prime-Power Solution Cases -/

/-- For a prime `p ≡ 1 (mod 3)` and `l ≥ 1`, `omega (p ^ l) = 2`. -/
theorem omega_prime_pow_eq_two_of_mod_three_eq_one {p l : ℕ} (hp : p.Prime)
    (hpmod : p % 3 = 1) (hl : 1 ≤ l) :
    omega (p ^ l) = 2 := by
  have hp3 : p ≠ 3 := by omega
  have hpos : 0 < omega (p ^ l) := (omega_prime_pow_pos_iff_mod_three hp hp3 hl).mpr hpmod
  rcases omega_prime_pow_zero_or_two hp hp3 hl with h0 | h2
  · omega
  · exact h2

/-- For a prime `p ≡ 2 (mod 3)` and `l ≥ 1`, `omega (p ^ l) = 0`. -/
theorem omega_prime_pow_eq_zero_of_mod_three_eq_two {p l : ℕ} (hp : p.Prime)
    (hpmod : p % 3 = 2) (hl : 1 ≤ l) :
    omega (p ^ l) = 0 := by
  have hp3 : p ≠ 3 := by omega
  have hnot_pos : ¬ (0 < omega (p ^ l)) := by
    rw [omega_prime_pow_pos_iff_mod_three hp hp3 hl]
    omega
  omega

/-! ### Product Formula over Prime Factorization -/

/-- If `n ≥ 1` has any prime factor `p ≡ 2 (mod 3)`, then `omega n = 0`. -/
theorem omega_eq_zero_of_prime_mod_three_eq_two {n : ℕ} (hn : 1 ≤ n)
    (h : ∃ p ∈ n.primeFactors, p % 3 = 2) :
    omega n = 0 := by
  obtain ⟨p, hp_mem, hpmod⟩ := h
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hk : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd (by omega) hdvd
  rw [omega_isMultiplicative.multiplicative_factorization omega (by omega)]
  refine Finset.prod_eq_zero ?_ (omega_prime_pow_eq_zero_of_mod_three_eq_two hp hpmod hk)
  rwa [Nat.support_factorization]

/-- If `n ≥ 1` is divisible by `3 ^ k` for some `k > 1`, then `omega n = 0`. -/
theorem omega_eq_zero_of_nine_dvd {n : ℕ} (hn : 1 ≤ n) (h : ∃ k > 1, 3 ^ k ∣ n) :
    omega n = 0 := by
  obtain ⟨k, hk, hdvd⟩ := h
  have hle : k ≤ n.factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp hdvd
  have h3_dvd : 3 ∣ n := dvd_trans (dvd_pow_self 3 (by omega : k ≠ 0)) hdvd
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, by omega⟩
  rw [omega_isMultiplicative.multiplicative_factorization omega (by omega)]
  refine Finset.prod_eq_zero ?_ (omega_three_pow_of_one_lt (by omega : 1 < n.factorization 3))
  rwa [Nat.support_factorization]

/-- If `n ≥ 1` has no prime factor `p ≡ 2 (mod 3)` and is not divisible by `3 ^ k` for any
`k > 1`, then `omega n = 2 ^ r` where `r` is the number of distinct prime factors of `n` not
equal to `3`. -/
theorem omega_eq_two_pow {n : ℕ} (hn : 1 ≤ n)
    (h2 : ∀ p ∈ n.primeFactors, p % 3 ≠ 2) (h3 : ∀ k > 1, ¬ (3 ^ k ∣ n)) :
    omega n = 2 ^ (n.primeFactors.erase 3).card := by
  rw [omega_isMultiplicative.multiplicative_factorization omega (by omega)]
  change ∏ p ∈ n.factorization.support, omega (p ^ n.factorization p) = _
  rw [Nat.support_factorization]
  have hfactor : ∀ p ∈ n.primeFactors.erase 3, omega (p ^ n.factorization p) = 2 := by
    intro p hp_erase
    obtain ⟨hp3, hp_mem⟩ := Finset.mem_erase.mp hp_erase
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hk : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd (by omega) hdvd
    have hp_ne0 : p % 3 ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3'
      · omega
      · exact hp3 h3'.symm
    have hp_ne2 : p % 3 ≠ 2 := h2 p hp_mem
    have hpmod : p % 3 = 1 := by omega
    exact omega_prime_pow_eq_two_of_mod_three_eq_one hp hpmod hk
  by_cases h3_mem : 3 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase n.primeFactors _ h3_mem]
    have hdvd3 : 3 ∣ n := Nat.dvd_of_mem_primeFactors h3_mem
    have hk_ge1 : 1 ≤ n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by omega) hdvd3
    have hk_le1 : n.factorization 3 ≤ 1 := by
      by_contra hgt
      have hk_gt1 : 1 < n.factorization 3 := by omega
      exact h3 (n.factorization 3) hk_gt1 (Nat.ordProj_dvd n 3)
    have hk_eq1 : n.factorization 3 = 1 := by omega
    rw [hk_eq1, pow_one, omega_three_one, one_mul, Finset.prod_congr rfl hfactor,
      Finset.prod_const]
  · rw [Finset.erase_eq_of_notMem h3_mem] at hfactor ⊢
    rw [Finset.prod_congr rfl hfactor, Finset.prod_const]

/-- Closed-form prime-factorization formula for `omega n` (`n ≥ 1`), proved unconditionally from
first principles. -/
theorem omega_fact_product {n : ℕ} (hn : 1 ≤ n) :
    omega n =
      if n.factorization 3 ≤ 1 ∧ ∀ p ∈ n.primeFactors.erase 3, p % 3 = 1 then
        2 ^ (n.primeFactors.erase 3).card
      else 0 := by
  split_ifs with h
  · refine omega_eq_two_pow hn (fun p hp hp2 ↦ ?_) (fun k hk hdvd ↦ ?_)
    · by_cases hp3 : p = 3
      · subst hp3; omega
      · exact absurd (h.2 p (Finset.mem_erase.mpr ⟨hp3, hp⟩)) (by omega)
    · have hle : k ≤ n.factorization 3 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp hdvd
      omega
  · rw [not_and_or] at h
    rcases h with h3 | hp
    · have hgt : 1 < n.factorization 3 := by omega
      exact omega_eq_zero_of_nine_dvd hn ⟨n.factorization 3, hgt, Nat.ordProj_dvd n 3⟩
    · push Not at hp
      obtain ⟨p, hp_mem, hp_ne⟩ := hp
      obtain ⟨hp3, hpf⟩ := Finset.mem_erase.mp hp_mem
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf
      have hp0 : p % 3 ≠ 0 := fun h0 ↦ by
        rcases hprime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
        · omega
        · exact hp3 h3.symm
      exact omega_eq_zero_of_prime_mod_three_eq_two hn ⟨p, hpf, by omega⟩

end Papers.arxiv_2501_09170
