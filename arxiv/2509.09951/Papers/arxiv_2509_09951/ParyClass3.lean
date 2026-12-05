module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengen Fang, Lanqiang Li, Fuyin Tian, Li
   Liu, "Several new classes of optimal p-ary cyclic codes", arXiv:2509.09951 (v1),
   https://arxiv.org/abs/2509.09951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09951.Defs

import Papers.arxiv_2509_09951.Preliminaries
import Papers.arxiv_2509_09951.BaseCode
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Third Class of Optimal $p$-ary Cyclic Codes and Theorem 3.11 Refutation

Formalizes Subsection 3.3 (`Lemma 3.10`, repaired `Theorem 3.11` sufficiency, counterexamples and
explicit universal negation of `Theorem 3.11` necessity, and `Remarks 3–4`) of
`arXiv:2509.09951v1` (*Several new classes of optimal $p$-ary cyclic codes*) using standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.09951».lemma_3_10_coset_t`
* `Papers.«arxiv-2509.09951».theorem_3_11_optimal_code_sufficient`
* `Papers.«arxiv-2509.09951».theorem_3_11_only_if_counterexample_p5_m1`
* `Papers.«arxiv-2509.09951».theorem_3_11_only_if_counterexample_p13_m1`
* `Papers.«arxiv-2509.09951».theorem_3_11_only_if_counterexample_p5_m3`
* `Papers.«arxiv-2509.09951».not_theorem_3_11_well_defined_iff`
* `Papers.«arxiv-2509.09951».not_theorem_3_11_well_defined_m_gt_two_iff`
* `Papers.«arxiv-2509.09951».not_theorem_3_11_literal_iff`
* `Papers.«arxiv-2509.09951».theorem_3_11_standing_nonvacuity`
* `Papers.«arxiv-2509.09951».remark_3_distinct_cosets`
* `Papers.«arxiv-2509.09951».remark_3_distinct_codes`
* `Papers.«arxiv-2509.09951».remark_4_s_inv_and_equivalence`
* `Papers.«arxiv-2509.09951».remark_4_code_equiv_one`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Subsection 3.3
  (Lemma 3.10, Theorem 3.11, Remarks 3–4).

## Formalization notes

* **Theorem 3.11 necessity (`"only if"`)**: `Fang_Mengen.tex` states that
  $\mathcal{C}_p(0, s, t)$ ($t = r(p^m - 1)/4 - 1$, $r \in \{1, 3\}$) achieves optimal parameters
  $[p^m - 1, p^m - 2m - 2, 4]$ *if and only if* $(p \equiv 1 \pmod 4 \land 4 \mid m)$ or
  $(p \equiv 3 \pmod 4 \land 8 \mid m)$. While sufficiency holds
  (`theorem_3_11_optimal_code_sufficient`), necessity fails both at $m = 1$ — for
  $(p, m, r) = (5, 1, 3)$ (`theorem_3_11_only_if_counterexample_p5_m1`, giving $[4, 1, 4]$) and
  $(p, m, r) = (13, 1, 1)$ (`theorem_3_11_only_if_counterexample_p13_m1`, giving $[12, 9, 4]$) —
  and at $m = 3$ — for $(p, m, r) = (5, 3, 1)$ (`theorem_3_11_only_if_counterexample_p5_m3`,
  giving $[124, 117, 4]$ with $t = 30 \in C_6$) — refuting the universal equivalence even for
  $m > 2$ (`not_theorem_3_11_well_defined_iff`, `not_theorem_3_11_well_defined_m_gt_two_iff`,
  `not_theorem_3_11_literal_iff`).
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial TauCeti ZMod

/-! ### Subsection 3.3: Third Class of Optimal $p$-ary Cyclic Codes -/

section Class3

private lemma sq_pow_fix {E : Type*} [Monoid E] (x : E) (q : ℕ) (hx : x ^ q = x) :
    (x ^ 2) ^ q = x ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hx]

/-- **Lemma 3.10**: for an odd prime `p ≥ 5`, `m ≥ 1` with `4 ∣ m`, and `r ∈ {1, 3}`, letting
`s = (p^m + 1)/2` and `t = r * (p^m - 1) / 4 - 1`, we have `#(C_t) = m` and `t ∉ C_s`. -/
theorem lemma_3_10_coset_t {p m r : ℕ} (hp_prime : Nat.Prime p) (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hm4 : 4 ∣ m) (hr : r = 1 ∨ r = 3) :
    let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    let t : ZMod (p ^ m - 1) := ((r * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
    #(cyclotomicCoset (p ^ m - 1) p t) = m ∧ t ∉ cyclotomicCoset (p ^ m - 1) p s := by
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hm_even : Even m := hm4.even (by decide)
  have hm_ge4 : 4 ≤ m := by rcases hm4 with ⟨k, rfl⟩; omega
  have hP_ge : 5 ^ 4 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 4) (Nat.pow_le_pow_right (by omega) hm_ge4)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have h8 : 8 ∣ p ^ m - 1 := eight_dvd_pow_sub_one_of_even hp_odd hm_even
  set u := (p ^ m - 1) / 4; have h4u : p ^ m - 1 = 4 * u := by omega
  have hu_even : Even u := by rcases h8 with ⟨v, hv⟩; exact ⟨v, by omega⟩
  have ht_eq : r * (p ^ m - 1) / 4 - 1 = r * u - 1 := by
    rw [h4u, show r * (4 * u) = (r * u) * 4 by ring, Nat.mul_div_cancel _ (by decide : 0 < 4)]
  set t_nat := r * u - 1
  have ht_bounds : 1 ≤ t_nat ∧ t_nat ≤ p ^ m - 2 := by rcases hr with rfl | rfl <;> omega
  have hg_one : Nat.gcd t_nat (p ^ m - 1) = 1 := by
    have hdvd4 : Nat.gcd t_nat (p ^ m - 1) ∣ 4 := by
      rcases hr with rfl | rfl
      · rw [← show (p ^ m - 1) - 4 * t_nat = 4 by omega]
        exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 4)
      · rw [← show 3 * (p ^ m - 1) - 4 * t_nat = 4 by omega]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 4)
    have ht_odd : Odd t_nat := by
      rcases hu_even with ⟨v, hv⟩; rcases hr with rfl | rfl
      · exact ⟨v - 1, by omega⟩
      · exact ⟨3 * v - 1, by omega⟩
    have hnot2 : ¬ 2 ∣ Nat.gcd t_nat (p ^ m - 1) := fun h2 ↦
      Nat.not_even_iff_odd.mpr ht_odd (even_iff_two_dvd.mpr (h2.trans (Nat.gcd_dvd_left _ _)))
    have hpos : 0 < Nat.gcd t_nat (p ^ m - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hle := Nat.le_of_dvd (by decide) hdvd4
    rcases Nat.lt_or_eq_of_le hle with hlt4 | h4
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt4) with hlt3 | h3
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt3) with _ | h2
        · omega
        · exact absurd ⟨1, by omega⟩ hnot2
      · rw [h3] at hdvd4; exact absurd hdvd4 (by decide)
    · exact absurd ⟨2, by omega⟩ hnot2
  refine ⟨?_, ?_⟩
  · rw [ht_eq]
    exact lemma_2_2_card_cyclotomicCoset_of_lt hp_prime hm ht_bounds.1 ht_bounds.2 (by omega)
  · rw [ht_eq]; intro hmem
    obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp hmem
    set i := k % m; have hi_lt : i < m := Nat.mod_lt k (by omega)
    have hki : (t_nat : ZMod (p ^ m - 1)) =
        (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1)) * (p : ZMod (p ^ m - 1)) ^ i := by
      rw [hk, ← Nat.div_add_mod k m, pow_add, pow_mul,
        zmod_prime_pow_m_eq_one hp_prime.one_lt hm, one_pow, one_mul]
    have h4t : ((4 * t_nat : ℕ) : ZMod (p ^ m - 1)) = -4 := by
      have heq : 4 * t_nat + 4 = r * (p ^ m - 1) := by rcases hr with rfl | rfl <;> omega
      have h0 : ((4 * t_nat + 4 : ℕ) : ZMod (p ^ m - 1)) = 0 := by
        rw [heq, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [Nat.cast_add, Nat.cast_ofNat] at h0; exact eq_neg_of_add_eq_zero_left h0
    have h4s : ((4 * ((p ^ m + 1) / 2) : ℕ) : ZMod (p ^ m - 1)) = 4 := by
      have heq : 4 * ((p ^ m + 1) / 2) = 2 * (p ^ m - 1) + 4 := by
        rcases hp_odd.pow (n := m) with ⟨v, hv⟩; omega
      rw [heq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, Nat.cast_ofNat]
    have hzero : ((4 * (p ^ i + 1) : ℕ) : ZMod (p ^ m - 1)) = 0 := by
      have h4 := congrArg ((4 : ZMod (p ^ m - 1)) * ·) hki
      rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, h4t, ← mul_assoc, ← Nat.cast_mul, h4s] at h4
      have h4' : (4 : ZMod (p ^ m - 1)) * ((p : ZMod (p ^ m - 1)) ^ i + 1) = 0 := by
        linear_combination -h4
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using h4'
    have hdvd_u : u ∣ p ^ i + 1 := Nat.dvd_of_mul_dvd_mul_left (by decide)
      (h4u ▸ (ZMod.natCast_eq_zero_iff _ _).mp hzero)
    have hpi_le : p ^ i ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp_prime.pos (by omega)
    have hpm1_mul := pow_pred_mul_five_le hp hm
    have hle := Nat.le_of_dvd (by positivity) hdvd_u; omega

private lemma eta_eq_one_of_quad_const_neg_one {p m : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (hcond : (p % 4 = 1 ∧ 4 ∣ m) ∨ (p % 4 = 3 ∧ 8 ∣ m))
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {b : ZMod p} {y : E} (hy0 : y ≠ 0)
    (hquad : y ^ 2 + algebraMap (ZMod p) E b * y - 1 = 0) :
    quarticChar E y = 1 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hcharE : CharP E p := charP_of_algebra_zmod
  have hm4 : 4 ∣ m := by
    rcases hcond with ⟨_, h4⟩ | ⟨_, h8⟩
    · exact h4
    · exact dvd_trans (by decide) h8
  by_cases hyp : y ^ p = y
  · rw [quarticChar_def, hcard]
    exact lemma_2_6_pow_sub_one_div_four_eq_one hp_odd hp_prime.one_lt hm4 hy0 hyp
  · have hquad_frob : (y ^ p) ^ 2 + algebraMap (ZMod p) E b * (y ^ p) - 1 = 0 := by
      have hpow := congrArg (· ^ p) hquad
      rw [zero_pow hp_prime.pos.ne', sub_eq_add_neg, add_pow_char, add_pow_char, mul_pow,
        ← pow_mul, mul_comm 2 p, pow_mul, ← map_pow, ZMod.pow_card,
        hp_odd.neg_one_pow, ← sub_eq_add_neg] at hpow; exact hpow
    have hsum : y ^ p + y + algebraMap (ZMod p) E b = 0 :=
      (mul_eq_zero.mp (by linear_combination hquad_frob - hquad :
        (y ^ p - y) * (y ^ p + y + algebraMap (ZMod p) E b) = 0)).resolve_left
        (sub_ne_zero.mpr hyp)
    have hprod_one : y ^ (2 * (p + 1)) = 1 := by
      have hprod_neg1 : y ^ (p + 1) = -1 := by rw [pow_succ']; linear_combination -hquad + y * hsum
      rw [mul_comm 2 (p + 1), pow_mul, hprod_neg1]; ring
    rw [quarticChar_def, hcard]
    rcases hcond with ⟨hp1, _⟩ | ⟨_, hm8⟩
    · have hdvd_exp : 2 * (p + 1) ∣ (p ^ m - 1) / 4 := by
        rcases hm4 with ⟨k, rfl⟩
        have hgeom : p ^ (4 * k) - 1 = (p ^ 2 - 1) * ∑ i ∈ Finset.range (2 * k), (p ^ 2) ^ i := by
          have h1 := geom_sum_mul (R := ℤ) ((p : ℤ) ^ 2) (2 * k)
          rw [← pow_mul, show 2 * (2 * k) = 4 * k by ring] at h1
          have hle1 : 1 ≤ p ^ (4 * k) := Nat.one_le_pow _ p hp_prime.pos
          have hle2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_prime.pos
          zify [hle1, hle2]
          linear_combination -h1
        have hsum_even : Even (∑ i ∈ Finset.range (2 * k), (p ^ 2) ^ i) := by
          refine Nat.even_iff.mpr ?_; rw [Finset.sum_nat_mod]
          have h1 : ∑ i ∈ Finset.range (2 * k), (p ^ 2) ^ i % 2 = 2 * k := by
            calc ∑ i ∈ Finset.range (2 * k), (p ^ 2) ^ i % 2
                = ∑ _ ∈ Finset.range (2 * k), 1 :=
                  Finset.sum_congr rfl fun i _ ↦ Nat.odd_iff.mp hp_odd.pow.pow
              _ = 2 * k := by simp
          rw [h1]; omega
        have hp2_fac : p ^ 2 - 1 = (p + 1) * (p - 1) := by
          have hsq := Nat.sq_sub_sq p 1; simpa only [one_pow] using hsq
        rcases hsum_even with ⟨u, hu⟩; rcases (show 4 ∣ p - 1 by omega) with ⟨v, hv⟩
        have hfull : p ^ (4 * k) - 1 = 4 * (2 * (p + 1) * (v * u)) := by
          rw [hgeom, hp2_fac, hu, hv]; ring
        exact ⟨v * u, by omega⟩
      rcases hdvd_exp with ⟨q, hq⟩; rw [hq, pow_mul, hprod_one, one_pow]
    · have hy_p2 : y ^ (p ^ 2) = y := by
        have hfin : Finite E := Fintype.finite ‹Fintype E›
        have halg : Algebra.IsAlgebraic (ZMod p) E := Algebra.IsAlgebraic.of_finite (ZMod p) E
        simpa [ZMod.card] using lemma_2_5_root_quadratic_pow_sq (Or.inl one_ne_zero)
          (by rw [map_one, one_mul, map_neg, map_one, ← sub_eq_add_neg]; exact hquad :
            algebraMap (ZMod p) E 1 * y ^ 2 + algebraMap (ZMod p) E b * y +
              algebraMap (ZMod p) E (-1) = 0)
      rcases hm8 with ⟨k, rfl⟩
      have hlem := lemma_2_6_pow_sub_one_div_four_eq_one (hp_odd.pow (n := 2))
        (Nat.one_lt_pow (by decide : 2 ≠ 0) hp_prime.one_lt) ⟨k, rfl⟩ hy0 hy_p2
      rwa [← pow_mul, show 2 * (4 * k) = 8 * k by ring] at hlem

private lemma quadraticChar_eq_one_of_quad_fix {p m : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (hcond : (p % 4 = 1 ∧ 4 ∣ m) ∨ (p % 4 = 3 ∧ 8 ∣ m))
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {z : E} (hz0 : z ≠ 0)
    (hfrob1 : p % 4 = 1 → z ^ (p ^ 2) = z) (hfrob3 : p % 4 = 3 → z ^ (p ^ 4) = z) :
    quadraticChar E z = 1 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five hp
  have hz_half : z ^ ((p ^ m - 1) / 2) = 1 := by
    rcases hcond with ⟨hp1, ⟨k, rfl⟩⟩ | ⟨hp3, ⟨k, rfl⟩⟩
    · have hlem := lemma_2_6_pow_sub_one_div_two_eq_one (hp_odd.pow (n := 2))
        (Nat.one_lt_pow (by decide : 2 ≠ 0) hp_prime.one_lt) (even_two_mul k) hz0 (hfrob1 hp1)
      rwa [← pow_mul, show 2 * (2 * k) = 4 * k by ring] at hlem
    · have hlem := lemma_2_6_pow_sub_one_div_two_eq_one (hp_odd.pow (n := 4))
        (Nat.one_lt_pow (by decide : 4 ≠ 0) hp_prime.one_lt) (even_two_mul k) hz0 (hfrob3 hp3)
      rwa [← pow_mul, show 4 * (2 * k) = 8 * k by ring] at hlem
  have hqc := quadraticChar_eq_pow_of_char_ne_two' hring z
  have hdiv_eq : Fintype.card E / 2 = (p ^ m - 1) / 2 := by
    rw [hcard]; rcases hp_odd.pow (n := m) with ⟨u, hu⟩; omega
  rw [hdiv_eq, hz_half] at hqc
  rcases quadraticChar_dichotomy hz0 with h1 | hm1
  · exact h1
  · rw [hm1, Int.cast_neg, Int.cast_one] at hqc
    exact absurd (by linear_combination -hqc : (2 : E) = 0) (two_ne_zero_of_ge_five hp)

private lemma thm_3_11_no_weight_three_unit_third {p m r : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (hm : 1 ≤ m) (hr : r = 1 ∨ r = 3)
    (hcond : (p % 4 = 1 ∧ 4 ∣ m) ∨ (p % 4 = 3 ∧ 8 ∣ m))
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1))
    {d₁ d₂ : ZMod p} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    {y₁ y₂ : E} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₁_ne1 : y₁ ≠ 1) (hy₂_ne1 : y₂ ≠ 1)
    (h1d : algebraMap (ZMod p) E d₁ + algebraMap (ZMod p) E d₂ + 1 = 0)
    (hs_eq : algebraMap (ZMod p) E d₁ * y₁ ^ ((p ^ m + 1) / 2) +
      algebraMap (ZMod p) E d₂ * y₂ ^ ((p ^ m + 1) / 2) + 1 = 0)
    (ht_eq : algebraMap (ZMod p) E d₁ * y₁ ^ (r * (p ^ m - 1) / 4 - 1) +
      algebraMap (ZMod p) E d₂ * y₂ ^ (r * (p ^ m - 1) / 4 - 1) + 1 = 0) : False := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hcharE : CharP E p := charP_of_algebra_zmod
  have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five hp
  have hm4 : 4 ∣ m := by
    rcases hcond with ⟨_, h4⟩ | ⟨_, h8⟩
    · exact h4
    · exact dvd_trans (by decide) h8
  have hm_ge4 : 4 ≤ m := by rcases hm4 with ⟨k, rfl⟩; omega
  have hP_ge : 5 ^ 4 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 4) (Nat.pow_le_pow_right (by omega) hm_ge4)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have h4pm : 4 ∣ p ^ m - 1 := four_dvd_pow_sub_one_of_even hp_odd (hm4.even (by decide))
  set u := (p ^ m - 1) / 4; have h4u : p ^ m - 1 = 4 * u := by omega
  have ht_eq_nat : r * (p ^ m - 1) / 4 - 1 = r * u - 1 := by
    rw [h4u, show r * (4 * u) = (r * u) * 4 by ring, Nat.mul_div_cancel _ (by decide)]
  set ζ : E := β ^ u
  have hζ_sq : ζ ^ 2 = -1 := by
    have h4 : ζ ^ 4 = 1 := by
      dsimp [ζ]; rw [← pow_mul, show u * 4 = p ^ m - 1 by omega, hβ.pow_eq_one]
    have hne1 : ζ ^ 2 ≠ 1 := fun h1 ↦ by
      have hdvd := hβ.pow_eq_one_iff_dvd (u * 2) |>.mp (by dsimp [ζ] at h1; rwa [← pow_mul] at h1)
      have hle := Nat.le_of_dvd (by omega) hdvd; omega
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by linear_combination h4 :
      (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0)).resolve_left (sub_ne_zero.mpr hne1))
  have hζ_fix : (p % 4 = 1 → ζ ^ p = ζ) ∧ (p % 4 = 3 → ζ ^ (p ^ 2) = ζ) := by
    have h4 : ζ ^ 4 = 1 := by calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hζ_sq]
      _ = 1 := by ring
    refine ⟨fun hp1 ↦ ?_, fun hp3 ↦ ?_⟩
    · calc ζ ^ p = ζ ^ (4 * ((p - 1) / 4) + 1) := by rw [show 4 * ((p - 1) / 4) + 1 = p by omega]
        _ = (ζ ^ 4) ^ ((p - 1) / 4) * ζ := by rw [pow_succ, pow_mul]
        _ = ζ := by rw [h4, one_pow, one_mul]
    · have hp2_sub : p ^ 2 = 4 * ((p ^ 2 - 1) / 4) + 1 := by
        have h4p2 := four_dvd_pow_sub_one_of_even hp_odd even_two
        have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_prime.pos; omega
      calc ζ ^ (p ^ 2) = ζ ^ (4 * ((p ^ 2 - 1) / 4) + 1) := by rw [← hp2_sub]
        _ = (ζ ^ 4) ^ ((p ^ 2 - 1) / 4) * ζ := by rw [pow_succ, pow_mul]
        _ = ζ := by rw [h4, one_pow, one_mul]
  have hpow_t : ∀ {y : E}, y ≠ 0 → y ^ (r * (p ^ m - 1) / 4 - 1) = (quarticChar E y) ^ r * y⁻¹ := by
    intro y hy0; rw [ht_eq_nat]
    have hru_pos : 1 ≤ r * u := by rcases hr with rfl | rfl <;> omega
    have hmul : y ^ (r * u - 1) * y = (quarticChar E y) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel hru_pos, quarticChar_def, hcard, ← pow_mul, mul_comm u r]
    rw [← hmul, mul_inv_cancel_right₀ hy0]
  have hε_cases : ∀ y : E,
      (quadraticChar E y = 1 → (quarticChar E y) ^ r = 1 ∨ (quarticChar E y) ^ r = -1) ∧
      (quadraticChar E y = -1 → (quarticChar E y) ^ r = ζ ∨ (quarticChar E y) ^ r = -ζ) := by
    intro y; have hsq := quarticChar_sq (E := E) hring (by rw [hcard]; exact h4pm) y
    refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
    · rw [h1, Int.cast_one] at hsq
      rcases mul_eq_zero.mp (by linear_combination hsq :
        (quarticChar E y - 1) * (quarticChar E y + 1) = 0) with hsub | hadd
      · rw [sub_eq_zero.mp hsub, one_pow]; exact Or.inl rfl
      · rw [eq_neg_of_add_eq_zero_left hadd]; rcases hr with rfl | rfl <;> right <;> ring
    · rw [hm1, Int.cast_neg, Int.cast_one, ← hζ_sq] at hsq
      rcases mul_eq_zero.mp (by linear_combination hsq :
        (quarticChar E y - ζ) * (quarticChar E y + ζ) = 0) with hsub | hadd
      · rw [sub_eq_zero.mp hsub]; rcases hr with rfl | rfl
        · left; ring
        · right; calc ζ ^ 3 = ζ ^ 2 * ζ := by ring
            _ = (-1) * ζ := by rw [hζ_sq]
            _ = -ζ := by ring
      · rw [eq_neg_of_add_eq_zero_left hadd]; rcases hr with rfl | rfl
        · right; ring
        · left; calc (-ζ) ^ 3 = -(ζ ^ 2 * ζ) := by ring
            _ = -((-1) * ζ) := by rw [hζ_sq]
            _ = ζ := by ring
  have hmaster : ∀ {d₁' d₂' : ZMod p} {z₁ z₂ : E},
      d₁' ≠ 0 → d₂' ≠ 0 → z₁ ≠ 0 → z₂ ≠ 0 →
      algebraMap (ZMod p) E d₁' * ((quadraticChar E z₁ : E) * z₁) +
        algebraMap (ZMod p) E d₂' * ((quadraticChar E z₂ : E) * z₂) + 1 = 0 →
      algebraMap (ZMod p) E d₁' * ((quarticChar E z₁) ^ r * z₁⁻¹) +
        algebraMap (ZMod p) E d₂' * ((quarticChar E z₂) ^ r * z₂⁻¹) + 1 = 0 →
      let D₁ := algebraMap (ZMod p) E d₁'; let D₂ := algebraMap (ZMod p) E d₂'
      let μ₁ : E := (quadraticChar E z₁ : E); let μ₂ : E := (quadraticChar E z₂ : E)
      let ε₁ := (quarticChar E z₁) ^ r; let ε₂ := (quarticChar E z₂) ^ r
      (D₁ * μ₁) * z₁ ^ 2 + (D₁ ^ 2 * ε₁ * μ₁ - μ₂ * ε₂ * D₂ ^ 2 + 1) * z₁ + D₁ * ε₁ = 0 ∧
        z₂ = -μ₂ * D₂⁻¹ * (1 + D₁ * μ₁ * z₁) := by
    intro d₁' d₂' z₁ z₂ hd₁' hd₂' hz₁ hz₂ hsy hty
    set D₁ := algebraMap (ZMod p) E d₁'; set D₂ := algebraMap (ZMod p) E d₂'
    set μ₁ : E := (quadraticChar E z₁ : E); set μ₂ : E := (quadraticChar E z₂ : E)
    set ε₁ := (quarticChar E z₁) ^ r; set ε₂ := (quarticChar E z₂) ^ r
    have hD₂ : D₂ ≠ 0 := algebraMap_zmod_ne_zero hd₂'
    have hμ₂_sq : μ₂ ^ 2 = 1 := by rcases quadraticChar_dichotomy hz₂ with h | h <;> simp [μ₂, h]
    have hz₂_eq : z₂ = -μ₂ * D₂⁻¹ * (1 + D₁ * μ₁ * z₁) := by
      have h1 : D₂ * z₂ = -μ₂ * (1 + D₁ * μ₁ * z₁) := by
        calc D₂ * z₂ = D₂ * (μ₂ ^ 2 * z₂) := by rw [hμ₂_sq, one_mul]
          _ = μ₂ * (D₂ * (μ₂ * z₂)) := by ring
          _ = μ₂ * (-(1 + D₁ * μ₁ * z₁)) := by congr 1; linear_combination hsy
          _ = -μ₂ * (1 + D₁ * μ₁ * z₁) := by ring
      calc z₂ = D₂⁻¹ * (D₂ * z₂) := (inv_mul_cancel_left₀ hD₂ z₂).symm
        _ = -μ₂ * D₂⁻¹ * (1 + D₁ * μ₁ * z₁) := by rw [h1]; ring
    have h1_lin : 1 + D₁ * μ₁ * z₁ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hz₂_eq; exact hz₂ hz₂_eq
    have hz₂_inv : z₂⁻¹ = -μ₂ * D₂ * (1 + D₁ * μ₁ * z₁)⁻¹ := by
      have hneg_inv : (-μ₂)⁻¹ = -μ₂ := inv_eq_of_mul_eq_one_left (by
        calc (-μ₂) * (-μ₂) = μ₂ ^ 2 := by ring
          _ = 1 := hμ₂_sq)
      rw [hz₂_eq, mul_inv, mul_inv, inv_inv, hneg_inv]
    rw [hz₂_inv] at hty
    have hmul : (D₁ * (ε₁ * z₁⁻¹) + D₂ * (ε₂ * (-μ₂ * D₂ * (1 + D₁ * μ₁ * z₁)⁻¹)) + 1) *
        (z₁ * (1 + D₁ * μ₁ * z₁)) = 0 := by rw [hty, zero_mul]
    have hsimp : (D₁ * (ε₁ * z₁⁻¹) + D₂ * (ε₂ * (-μ₂ * D₂ * (1 + D₁ * μ₁ * z₁)⁻¹)) + 1) *
        (z₁ * (1 + D₁ * μ₁ * z₁)) =
        (D₁ * μ₁) * z₁ ^ 2 + (D₁ ^ 2 * ε₁ * μ₁ - μ₂ * ε₂ * D₂ ^ 2 + 1) * z₁ + D₁ * ε₁ := by
      have h1 : D₁ * (ε₁ * z₁⁻¹) * (z₁ * (1 + D₁ * μ₁ * z₁)) =
          D₁ * ε₁ * (z₁⁻¹ * z₁) * (1 + D₁ * μ₁ * z₁) := by ring
      have h2 : D₂ * (ε₂ * (-μ₂ * D₂ * (1 + D₁ * μ₁ * z₁)⁻¹)) * (z₁ * (1 + D₁ * μ₁ * z₁)) =
          -μ₂ * ε₂ * D₂ ^ 2 * z₁ * ((1 + D₁ * μ₁ * z₁)⁻¹ * (1 + D₁ * μ₁ * z₁)) := by ring
      rw [add_mul, add_mul, h1, h2, inv_mul_cancel₀ hz₁, inv_mul_cancel₀ h1_lin]; ring
    rw [hsimp] at hmul; exact ⟨hmul, hz₂_eq⟩
  have hfix_eps_neg : ∀ y : E, quadraticChar E y = -1 →
      (p % 4 = 1 → ((quarticChar E y) ^ r) ^ p = (quarticChar E y) ^ r) ∧
      (p % 4 = 3 → ((quarticChar E y) ^ r) ^ (p ^ 2) = (quarticChar E y) ^ r) := by
    intro y hqy; rcases (hε_cases y).2 hqy with h | h
    · rw [h]; exact hζ_fix
    · rw [h]; exact ⟨fun hp1 ↦ by rw [hp_odd.neg_pow, hζ_fix.1 hp1],
        fun hp3 ↦ by rw [(hp_odd.pow (n := 2)).neg_pow, hζ_fix.2 hp3]⟩
  have hfrob_quad : ∀ {d₁' d₂' : ZMod p} {s ε₁ ε₂ z₁ : E},
      d₁' ≠ 0 → s ≠ 0 →
      (algebraMap (ZMod p) E d₁' * s) * z₁ ^ 2 +
        (algebraMap (ZMod p) E d₁' ^ 2 * ε₁ * s - (-1) * ε₂ * algebraMap (ZMod p) E d₂' ^ 2 + 1) *
          z₁ + algebraMap (ZMod p) E d₁' * ε₁ = 0 →
      (p % 4 = 1 → s ^ p = s ∧ ε₁ ^ p = ε₁ ∧ ε₂ ^ p = ε₂) →
      (p % 4 = 3 → s ^ (p ^ 2) = s ∧ ε₁ ^ (p ^ 2) = ε₁ ∧ ε₂ ^ (p ^ 2) = ε₂) →
      (p % 4 = 1 → z₁ ^ (p ^ 2) = z₁) ∧ (p % 4 = 3 → z₁ ^ (p ^ 4) = z₁) := by
    intro d₁' d₂' s ε₁ ε₂ z₁ hd₁' hs0 hq hf1 hf3
    set D₁ := algebraMap (ZMod p) E d₁'; set D₂ := algebraMap (ZMod p) E d₂'
    have hA : D₁ * s ≠ 0 := mul_ne_zero (algebraMap_zmod_ne_zero hd₁') hs0
    refine ⟨fun hp1 ↦ ?_, fun hp3 ↦ ?_⟩
    · obtain ⟨hs1, he1, he2⟩ := hf1 hp1
      have hd1p : D₁ ^ p = D₁ := by simpa using algebraMap_zmod_pow_prime_pow d₁' 1
      have hd2p : D₂ ^ p = D₂ := by simpa using algebraMap_zmod_pow_prime_pow d₂' 1
      have hfixB : (D₁ ^ 2 * ε₁ * s - (-1) * ε₂ * D₂ ^ 2 + 1) ^ p =
          D₁ ^ 2 * ε₁ * s - (-1) * ε₂ * D₂ ^ 2 + 1 := by
        simp only [sub_eq_add_neg, neg_mul, neg_neg, one_mul]
        rw [add_pow_char, add_pow_char, mul_pow, mul_pow, sq_pow_fix D₁ p hd1p, he1, hs1,
          mul_pow, he2, sq_pow_fix D₂ p hd2p, one_pow]
      simpa using lemma_2_5_root_quadratic_pow_sq_over 1
        (by simp [mul_pow, hd1p, hs1] : (D₁ * s) ^ (p ^ 1) = D₁ * s)
        (by simpa using hfixB) (by simp [mul_pow, hd1p, he1]) (Or.inl hA) hq
    · obtain ⟨hs3, he1, he2⟩ := hf3 hp3
      have hd1p2 : D₁ ^ (p ^ 2) = D₁ := algebraMap_zmod_pow_prime_pow d₁' 2
      have hd2p2 : D₂ ^ (p ^ 2) = D₂ := algebraMap_zmod_pow_prime_pow d₂' 2
      have hfixB : (D₁ ^ 2 * ε₁ * s - (-1) * ε₂ * D₂ ^ 2 + 1) ^ (p ^ 2) =
          D₁ ^ 2 * ε₁ * s - (-1) * ε₂ * D₂ ^ 2 + 1 := by
        simp only [sub_eq_add_neg, neg_mul, neg_neg, one_mul]
        rw [add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, sq_pow_fix D₁ (p ^ 2) hd1p2,
          he1, hs3, mul_pow, he2, sq_pow_fix D₂ (p ^ 2) hd2p2, one_pow]
      simpa [show 2 * 2 = 4 by decide] using lemma_2_5_root_quadratic_pow_sq_over 2
        (by rw [mul_pow, hd1p2, hs3]) hfixB (by rw [mul_pow, hd1p2, he1]) (Or.inl hA) hq
  have hs_y : algebraMap (ZMod p) E d₁ * ((quadraticChar E y₁ : E) * y₁) +
      algebraMap (ZMod p) E d₂ * ((quadraticChar E y₂ : E) * y₂) + 1 = 0 := by
    rwa [pow_add_one_div_two_eq_quadraticChar_mul hring hcard y₁,
      pow_add_one_div_two_eq_quadraticChar_mul hring hcard y₂] at hs_eq
  have ht_y : algebraMap (ZMod p) E d₁ * ((quarticChar E y₁) ^ r * y₁⁻¹) +
      algebraMap (ZMod p) E d₂ * ((quarticChar E y₂) ^ r * y₂⁻¹) + 1 = 0 := by
    rwa [hpow_t hy₁, hpow_t hy₂] at ht_eq
  have hcase11 : ∀ {d₁' d₂' : ZMod p} {z₁ z₂ : E},
      d₁' ≠ 0 → d₂' ≠ 0 → z₁ ≠ 0 → z₂ ≠ 0 → z₁ ≠ 1 → z₂ ≠ 1 →
      algebraMap (ZMod p) E d₁' + algebraMap (ZMod p) E d₂' + 1 = 0 →
      algebraMap (ZMod p) E d₁' * ((quadraticChar E z₁ : E) * z₁) +
        algebraMap (ZMod p) E d₂' * ((quadraticChar E z₂ : E) * z₂) + 1 = 0 →
      algebraMap (ZMod p) E d₁' * ((quarticChar E z₁) ^ r * z₁⁻¹) +
        algebraMap (ZMod p) E d₂' * ((quarticChar E z₂) ^ r * z₂⁻¹) + 1 = 0 →
      quadraticChar E z₁ = 1 → quadraticChar E z₂ = 1 → False := by
    intro d₁' d₂' z₁ z₂ hd₁' hd₂' hz₁ hz₂ hz₁_ne1 hz₂_ne1 h1d' hsy hty hq₁ hq₂
    have hsub_neg1 : ∀ {e₁ e₂ : ZMod p} {w₁ : E},
        e₁ ≠ 0 → w₁ ≠ 0 →
        algebraMap (ZMod p) E e₁ + algebraMap (ZMod p) E e₂ + 1 = 0 →
        (quarticChar E w₁) ^ r = -1 →
        (algebraMap (ZMod p) E e₁ * (1 : E)) * w₁ ^ 2 +
          (algebraMap (ZMod p) E e₁ ^ 2 * (-1 : E) * 1 -
            1 * (1 : E) * algebraMap (ZMod p) E e₂ ^ 2 + 1) * w₁ +
          algebraMap (ZMod p) E e₁ * (-1 : E) = 0 ∨
        (algebraMap (ZMod p) E e₁ * (1 : E)) * w₁ ^ 2 +
          (algebraMap (ZMod p) E e₁ ^ 2 * (-1 : E) * 1 -
            1 * (-1 : E) * algebraMap (ZMod p) E e₂ ^ 2 + 1) * w₁ +
          algebraMap (ZMod p) E e₁ * (-1 : E) = 0 → False := by
      intro e₁ e₂ w₁ he₁ hw₁ h1e hε₁' hq_or
      set D₁ := algebraMap (ZMod p) E e₁; set D₂ := algebraMap (ZMod p) E e₂
      have hD₁ : D₁ ≠ 0 := algebraMap_zmod_ne_zero he₁
      have hD₂_sub : D₂ = -1 - D₁ := by linear_combination h1e
      have hq_monic : ∃ b : ZMod p, w₁ ^ 2 + algebraMap (ZMod p) E b * w₁ - 1 = 0 := by
        rcases hq_or with hq | hq
        · refine ⟨-2 * (e₁ + 1), (mul_eq_zero.mp ?_).resolve_left hD₁⟩
          have hmap : algebraMap (ZMod p) E (-2 * (e₁ + 1)) = -2 * (D₁ + 1) := by
            rw [map_mul, map_neg, map_ofNat, map_add, map_one]
          rw [hmap]; rw [hD₂_sub] at hq; linear_combination hq
        · have hd₁_inv : D₁ * algebraMap (ZMod p) E e₁⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ he₁, map_one]
          refine ⟨2 + 2 * e₁⁻¹, (mul_eq_zero.mp ?_).resolve_left hD₁⟩
          have hmap : algebraMap (ZMod p) E (2 + 2 * e₁⁻¹) =
              2 + 2 * algebraMap (ZMod p) E e₁⁻¹ := by
            rw [map_add, map_mul, map_ofNat]
          rw [hmap]; rw [hD₂_sub] at hq
          calc D₁ * (w₁ ^ 2 + (2 + 2 * algebraMap (ZMod p) E e₁⁻¹) * w₁ - 1)
              = D₁ * w₁ ^ 2 + (2 * D₁ + 2 * (D₁ * algebraMap (ZMod p) E e₁⁻¹)) * w₁ - D₁ := by
                ring
            _ = (D₁ * 1) * w₁ ^ 2 + (D₁ ^ 2 * -1 * 1 - 1 * -1 * (-1 - D₁) ^ 2 + 1) * w₁ +
                  D₁ * -1 := by rw [hd₁_inv]; ring
            _ = 0 := hq
      obtain ⟨b, hb⟩ := hq_monic
      have h1 : (-1 : E) = 1 := by
        calc (-1 : E) = (quarticChar E w₁) ^ r := hε₁'.symm
          _ = 1 := by rw [eta_eq_one_of_quad_const_neg_one hp hcond hcard hw₁ hb, one_pow]
      exact two_ne_zero_of_ge_five hp (by linear_combination -h1)
    obtain ⟨hq, _⟩ := hmaster hd₁' hd₂' hz₁ hz₂ hsy hty
    rw [hq₁, hq₂] at hq; simp only [Int.cast_one] at hq
    rcases (hε_cases z₁).1 hq₁ with hε₁ | hε₁
    · rcases (hε_cases z₂).1 hq₂ with hε₂ | hε₂
      · set D₁ := algebraMap (ZMod p) E d₁'; set D₂ := algebraMap (ZMod p) E d₂'
        rw [hε₁, hε₂, show D₂ = -1 - D₁ by linear_combination h1d'] at hq
        have hfac : D₁ * (z₁ - 1) ^ 2 = 0 := by linear_combination hq
        exact hz₁_ne1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp hfac).resolve_left (algebraMap_zmod_ne_zero hd₁'))))
      · obtain ⟨hq_swap, _⟩ := hmaster hd₂' hd₁' hz₂ hz₁
          (by linear_combination hsy) (by linear_combination hty)
        rw [hq₂, hq₁, hε₂, hε₁] at hq_swap; simp only [Int.cast_one] at hq_swap
        exact hsub_neg1 hd₂' hz₂ (by linear_combination h1d') hε₂ (Or.inl hq_swap)
    · rw [hε₁] at hq
      rcases (hε_cases z₂).1 hq₂ with hε₂ | hε₂
      · rw [hε₂] at hq; exact hsub_neg1 hd₁' hz₁ h1d' hε₁ (Or.inl hq)
      · rw [hε₂] at hq; exact hsub_neg1 hd₁' hz₁ h1d' hε₁ (Or.inr hq)
  have hcase1m1 : ∀ {d₁' d₂' : ZMod p} {z₁ z₂ : E},
      d₁' ≠ 0 → d₂' ≠ 0 → z₁ ≠ 0 → z₂ ≠ 0 →
      algebraMap (ZMod p) E d₁' * ((quadraticChar E z₁ : E) * z₁) +
        algebraMap (ZMod p) E d₂' * ((quadraticChar E z₂ : E) * z₂) + 1 = 0 →
      algebraMap (ZMod p) E d₁' * ((quarticChar E z₁) ^ r * z₁⁻¹) +
        algebraMap (ZMod p) E d₂' * ((quarticChar E z₂) ^ r * z₂⁻¹) + 1 = 0 →
      quadraticChar E z₁ = 1 → quadraticChar E z₂ = -1 → False := by
    intro d₁' d₂' z₁ z₂ hd₁' hd₂' hz₁ hz₂ hsy hty hq₁ hq₂
    obtain ⟨hq, hz₂_eq⟩ := hmaster hd₁' hd₂' hz₁ hz₂ hsy hty
    rw [hq₁, hq₂] at hq hz₂_eq
    simp only [Int.cast_one, Int.cast_neg, neg_neg, one_mul, mul_one] at hq hz₂_eq
    have hε₁_fix : ∀ q : ℕ, Odd q → ((quarticChar E z₁) ^ r) ^ q = (quarticChar E z₁) ^ r := by
      intro q hq_odd; rcases (hε_cases z₁).1 hq₁ with h | h
      · rw [h, one_pow]
      · rw [h]; exact hq_odd.neg_one_pow
    have hz₁_frob := hfrob_quad hd₁' one_ne_zero (by simpa only [mul_one] using hq)
      (fun hp1 ↦ ⟨one_pow p, hε₁_fix p hp_odd, (hfix_eps_neg z₂ hq₂).1 hp1⟩)
      (fun hp3 ↦ ⟨one_pow (p ^ 2), hε₁_fix (p ^ 2) hp_odd.pow, (hfix_eps_neg z₂ hq₂).2 hp3⟩)
    have hq₂_one := quadraticChar_eq_one_of_quad_fix hp hcond hcard hz₂
      (fun hp1 ↦ by
        rw [hz₂_eq, mul_pow, add_pow_char_pow, one_pow, mul_pow, inv_pow,
          algebraMap_zmod_pow_prime_pow, algebraMap_zmod_pow_prime_pow, hz₁_frob.1 hp1])
      (fun hp3 ↦ by
        rw [hz₂_eq, mul_pow, add_pow_char_pow, one_pow, mul_pow, inv_pow,
          algebraMap_zmod_pow_prime_pow, algebraMap_zmod_pow_prime_pow, hz₁_frob.2 hp3])
    rw [hq₂] at hq₂_one; omega
  rcases quadraticChar_dichotomy hy₁ with hq₁ | hq₁ <;>
    rcases quadraticChar_dichotomy hy₂ with hq₂ | hq₂
  · exact hcase11 hd₁ hd₂ hy₁ hy₂ hy₁_ne1 hy₂_ne1 h1d hs_y ht_y hq₁ hq₂
  · exact hcase1m1 hd₁ hd₂ hy₁ hy₂ hs_y ht_y hq₁ hq₂
  · exact hcase1m1 hd₂ hd₁ hy₂ hy₁ (by linear_combination hs_y) (by linear_combination ht_y) hq₂ hq₁
  · obtain ⟨hq, _⟩ := hmaster hd₁ hd₂ hy₁ hy₂ hs_y ht_y
    rw [hq₁, hq₂] at hq; simp only [Int.cast_neg, Int.cast_one] at hq
    have hy₁_frob := hfrob_quad hd₁ (neg_ne_zero.mpr one_ne_zero) hq
      (fun hp1 ↦ ⟨hp_odd.neg_one_pow, (hfix_eps_neg y₁ hq₁).1 hp1, (hfix_eps_neg y₂ hq₂).1 hp1⟩)
      (fun hp3 ↦ ⟨(hp_odd.pow (n := 2)).neg_one_pow, (hfix_eps_neg y₁ hq₁).2 hp3,
        (hfix_eps_neg y₂ hq₂).2 hp3⟩)
    have hq₁_one := quadraticChar_eq_one_of_quad_fix hp hcond hcard hy₁ hy₁_frob.1 hy₁_frob.2
    rw [hq₁] at hq₁_one; omega

/-- **Theorem 3.11 (repaired sufficiency direction)**: for an odd prime `p ≥ 5`, `m ≥ 1`, and
`r ∈ {1, 3}`, if `(p % 4 = 1 ∧ 4 ∣ m)` or `(p % 4 = 3 ∧ 8 ∣ m)`, then for `s = (p^m + 1)/2` and
`t = r * (p^m - 1) / 4 - 1`, the cyclic code `C_p(0, s, t)` has parameters
`[p^m - 1, p^m - 2m - 2, 4]` and is distance-optimal. -/
theorem theorem_3_11_optimal_code_sufficient {p m r : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (hm : 1 ≤ m) (hr : r = 1 ∨ r = 3)
    (hcond : (p % 4 = 1 ∧ 4 ∣ m) ∨ (p % 4 = 3 ∧ 8 ∣ m))
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1)) :
    let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    let t : ZMod (p ^ m - 1) := ((r * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
    let C := cyclicCodeOfZeroSet (p := p) β {0, s, t}
    Module.finrank (ZMod p) C = p ^ m - 2 * m - 2 ∧
      (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 4 ∧
      IsDistanceOptimal C := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hm4 : 4 ∣ m := by
    rcases hcond with ⟨_, h4⟩ | ⟨_, h8⟩
    · exact h4
    · exact dvd_trans (by decide) h8
  have hm_ge4 : 4 ≤ m := by rcases hm4 with ⟨k, rfl⟩; omega
  have hP_ge : 5 ^ 4 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 4) (Nat.pow_le_pow_right (by omega) hm_ge4)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hmod1 : p ^ m % 4 = 1 := by
    have hdvd4 := four_dvd_pow_sub_one_of_even hp_odd (hm4.even (by decide)); omega
  obtain ⟨ht_card, hts⟩ := lemma_3_10_coset_t hp_prime hp hm hm4 hr
  set t_nat := r * (p ^ m - 1) / 4 - 1; set t : ZMod (p ^ m - 1) := (t_nat : ZMod (p ^ m - 1))
  have ht_lt : t_nat < p ^ m - 1 := by
    have h8 := eight_dvd_pow_sub_one_of_even hp_odd (hm4.even (by decide))
    rcases hr with rfl | rfl <;> omega
  have ht_val : t.val = t_nat := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
  have ht0 : t ≠ 0 := fun h0 ↦ by
    rw [h0, ZMod.cyclotomicCoset_zero, Finset.card_singleton] at ht_card; omega
  refine optimal_three_zero_of_no_weight_three hp hm hmod1 hcard hβ ht0 hts ht_card ?_
  intro d₂ d₃ x₁ x₂ x₃ hd₂ hd₃ hx₁ hx₂ hx₃ _ hx₁₃ hx₂₃ h1d hsd htd
  set d₁ : ZMod p := d₃⁻¹; set d₂' : ZMod p := d₂ * d₃⁻¹
  set y₁ : E := x₁ * x₃⁻¹; set y₂ : E := x₂ * x₃⁻¹
  have hscale : ∀ {a₁ a₂ a₃ : E},
      a₁ + algebraMap (ZMod p) E d₂ * a₂ + algebraMap (ZMod p) E d₃ * a₃ = 0 →
      algebraMap (ZMod p) E d₁ * a₁ + algebraMap (ZMod p) E d₂' * a₂ + a₃ = 0 := by
    intro a₁ a₂ a₃ h
    set D₃ := algebraMap (ZMod p) E d₃
    have hinv : D₃ * algebraMap (ZMod p) E d₃⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hd₃, map_one]
    have hmul : D₃ * (algebraMap (ZMod p) E d₁ * a₁ + algebraMap (ZMod p) E d₂' * a₂ + a₃) = 0 := by
      dsimp [d₁, d₂']; rw [map_mul]
      calc D₃ * (algebraMap (ZMod p) E d₃⁻¹ * a₁ +
              (algebraMap (ZMod p) E d₂ * algebraMap (ZMod p) E d₃⁻¹) * a₂ + a₃)
          = (D₃ * algebraMap (ZMod p) E d₃⁻¹) * a₁ +
              algebraMap (ZMod p) E d₂ * (D₃ * algebraMap (ZMod p) E d₃⁻¹) * a₂ + D₃ * a₃ := by ring
        _ = a₁ + algebraMap (ZMod p) E d₂ * a₂ + D₃ * a₃ := by rw [hinv]; ring
        _ = 0 := h
    exact (mul_eq_zero.mp hmul).resolve_left (algebraMap_zmod_ne_zero hd₃)
  have hdiv_x3 : ∀ {k : ℕ},
      algebraMap (ZMod p) E d₁ * x₁ ^ k + algebraMap (ZMod p) E d₂' * x₂ ^ k + x₃ ^ k = 0 →
      algebraMap (ZMod p) E d₁ * y₁ ^ k + algebraMap (ZMod p) E d₂' * y₂ ^ k + 1 = 0 := by
    intro k hk
    have hmul : (algebraMap (ZMod p) E d₁ * y₁ ^ k + algebraMap (ZMod p) E d₂' * y₂ ^ k + 1) *
        x₃ ^ k = 0 := by
      calc (algebraMap (ZMod p) E d₁ * (x₁ * x₃⁻¹) ^ k +
              algebraMap (ZMod p) E d₂' * (x₂ * x₃⁻¹) ^ k + 1) * x₃ ^ k
          = algebraMap (ZMod p) E d₁ * (x₁ * (x₃⁻¹ * x₃)) ^ k +
              algebraMap (ZMod p) E d₂' * (x₂ * (x₃⁻¹ * x₃)) ^ k + x₃ ^ k := by
            rw [mul_pow, mul_pow]; ring
        _ = algebraMap (ZMod p) E d₁ * x₁ ^ k + algebraMap (ZMod p) E d₂' * x₂ ^ k + x₃ ^ k := by
            rw [inv_mul_cancel₀ hx₃, mul_one, mul_one]
        _ = 0 := hk
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ hx₃)
  have htd_y : algebraMap (ZMod p) E d₁ * y₁ ^ (r * (p ^ m - 1) / 4 - 1) +
      algebraMap (ZMod p) E d₂' * y₂ ^ (r * (p ^ m - 1) / 4 - 1) + 1 = 0 := by
    have htd' : algebraMap (ZMod p) E d₁ * x₁ ^ t_nat +
        algebraMap (ZMod p) E d₂' * x₂ ^ t_nat + x₃ ^ t_nat = 0 := by
      have hsc := hscale htd; rwa [ht_val] at hsc
    exact hdiv_x3 htd'
  exact thm_3_11_no_weight_three_unit_third hp hm hr hcond hcard hβ
    (inv_ne_zero hd₃) (mul_ne_zero hd₂ (inv_ne_zero hd₃))
    (mul_ne_zero hx₁ (inv_ne_zero hx₃)) (mul_ne_zero hx₂ (inv_ne_zero hx₃))
    (fun h ↦ hx₁₃ ((mul_inv_eq_one₀ hx₃).mp h))
    (fun h ↦ hx₂₃ ((mul_inv_eq_one₀ hx₃).mp h))
    (by simpa only [mul_one] using
      hscale (a₁ := 1) (a₂ := 1) (a₃ := 1) (by simpa only [mul_one] using h1d))
    (hdiv_x3 (hscale hsd)) htd_y

/-- Counterexample 1 to the `"only if"` direction of Theorem 3.11: for `p = 5`, `m = 1`, `r = 3`,
`s = 3`, and `t = 2`, the cyclic code `C_5(0, 3, 2)` over `ZMod 5` (with primitive `4`-th root
`β = 2`) has optimal parameters `[4, 1, 4]` even though `¬ 4 ∣ 1`. -/
theorem theorem_3_11_only_if_counterexample_p5_m1 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let s : ZMod (5 ^ 1 - 1) := (((5 ^ 1 + 1) / 2 : ℕ) : ZMod (5 ^ 1 - 1))
    let t : ZMod (5 ^ 1 - 1) := ((3 * (5 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 1 - 1))
    let β : ZMod 5 := 2
    let C := cyclicCodeOfZeroSet (p := 5) β {0, s, t}
    IsPrimitiveRoot β (5 ^ 1 - 1) ∧
      Module.finrank (ZMod 5) C = 5 ^ 1 - 2 * 1 - 2 ∧
      (C : Set (Fin (5 ^ 1 - 1) → ZMod 5)).hammingMinDist = 4 ∧
      IsDistanceOptimal C ∧
      ¬ ((5 % 4 = 1 ∧ 4 ∣ 1) ∨ (5 % 4 = 3 ∧ 8 ∣ 1)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hβ : IsPrimitiveRoot (2 : ZMod 5) (5 ^ 1 - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hmod : l % 4 = 0 := by
      have hpow_mod : (2 : ZMod 5) ^ (l % 4) = 1 := by
        rw [← Nat.div_add_mod l 4, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide,
          one_pow, one_mul] at hl; exact hl
      have hfin : ∀ r : Fin 4, (2 : ZMod 5) ^ (r : ℕ) = 1 → (r : ℕ) = 0 := by decide
      exact hfin ⟨l % 4, Nat.mod_lt l (by decide)⟩ hpow_mod
    exact Nat.dvd_of_mod_eq_zero hmod
  have hts : ((3 * (5 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod 4) ∉
      cyclotomicCoset 4 5 (((5 ^ 1 + 1) / 2 : ℕ) : ZMod 4) := by
    intro hmem; obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp hmem
    have h5 : ((5 : ℕ) : ZMod 4) = 1 := by decide
    rw [h5, one_pow, mul_one] at hk; revert hk; decide
  have ht_card : #(cyclotomicCoset 4 5 ((3 * (5 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod 4)) = 1 := by
    have h5 : ((5 : ℕ) : ZMod 4) = 1 := by decide
    have hsub : cyclotomicCoset 4 5 ((3 * (5 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod 4) = {2} := by
      ext x; rw [ZMod.mem_cyclotomicCoset, Finset.mem_singleton]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨0, by simp [hx]⟩⟩
      rw [h5, one_pow, mul_one] at hk; exact hk
    rw [hsub, Finset.card_singleton]
  have hno3 : ∀ (d₂ d₃ x₁ x₂ x₃ : ZMod 5),
      d₂ ≠ 0 → d₃ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      1 + algebraMap (ZMod 5) (ZMod 5) d₂ + algebraMap (ZMod 5) (ZMod 5) d₃ = 0 →
      x₁ ^ ((5 ^ 1 + 1) / 2) +
        algebraMap (ZMod 5) (ZMod 5) d₂ * x₂ ^ ((5 ^ 1 + 1) / 2) +
        algebraMap (ZMod 5) (ZMod 5) d₃ * x₃ ^ ((5 ^ 1 + 1) / 2) = 0 →
      x₁ ^ ((3 * (5 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 1 - 1)).val +
        algebraMap (ZMod 5) (ZMod 5) d₂ *
          x₂ ^ ((3 * (5 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 1 - 1)).val +
        algebraMap (ZMod 5) (ZMod 5) d₃ *
          x₃ ^ ((3 * (5 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 1 - 1)).val = 0 → False := by
    intro d₂ d₃ x₁ x₂ x₃ _ _ _ _ hx₃ hx₁₂ hx₁₃ hx₂₃ h1d hsd htd
    change 1 + d₂ + d₃ = 0 at h1d
    change x₁ ^ 3 + d₂ * x₂ ^ 3 + d₃ * x₃ ^ 3 = 0 at hsd
    change x₁ ^ 2 + d₂ * x₂ ^ 2 + d₃ * x₃ ^ 2 = 0 at htd
    set y₁ : ZMod 5 := x₁ * x₃⁻¹; set y₂ : ZMod 5 := x₂ * x₃⁻¹
    have hd₃_eq : d₃ = -1 - d₂ := by linear_combination h1d
    have hsys : ∀ (d₂' y₁' y₂' : ZMod 5),
        y₁' ≠ 1 → y₂' ≠ 1 → y₁' ≠ y₂' →
        y₁' ^ 3 + d₂' * y₂' ^ 3 + (-1 - d₂') = 0 →
        y₁' ^ 2 + d₂' * y₂' ^ 2 + (-1 - d₂') = 0 → False := by decide
    have hys : y₁ ^ 3 + d₂ * y₂ ^ 3 + (-1 - d₂) = 0 := by
      have hmul : (y₁ ^ 3 + d₂ * y₂ ^ 3 + (-1 - d₂)) * x₃ ^ 3 = 0 := by
        calc (y₁ ^ 3 + d₂ * y₂ ^ 3 + (-1 - d₂)) * x₃ ^ 3
            = (x₁ * (x₃⁻¹ * x₃)) ^ 3 + d₂ * (x₂ * (x₃⁻¹ * x₃)) ^ 3 +
                (-1 - d₂) * x₃ ^ 3 := by dsimp [y₁, y₂]; ring
          _ = x₁ ^ 3 + d₂ * x₂ ^ 3 + d₃ * x₃ ^ 3 := by
              rw [inv_mul_cancel₀ hx₃, mul_one, mul_one, ← hd₃_eq]
          _ = 0 := hsd
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 3 hx₃)
    have hyt : y₁ ^ 2 + d₂ * y₂ ^ 2 + (-1 - d₂) = 0 := by
      have hmul : (y₁ ^ 2 + d₂ * y₂ ^ 2 + (-1 - d₂)) * x₃ ^ 2 = 0 := by
        calc (y₁ ^ 2 + d₂ * y₂ ^ 2 + (-1 - d₂)) * x₃ ^ 2
            = (x₁ * (x₃⁻¹ * x₃)) ^ 2 + d₂ * (x₂ * (x₃⁻¹ * x₃)) ^ 2 +
                (-1 - d₂) * x₃ ^ 2 := by dsimp [y₁, y₂]; ring
          _ = x₁ ^ 2 + d₂ * x₂ ^ 2 + d₃ * x₃ ^ 2 := by
              rw [inv_mul_cancel₀ hx₃, mul_one, mul_one, ← hd₃_eq]
          _ = 0 := htd
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hx₃)
    exact hsys d₂ y₁ y₂ (fun h ↦ hx₁₃ ((mul_inv_eq_one₀ hx₃).mp h))
      (fun h ↦ hx₂₃ ((mul_inv_eq_one₀ hx₃).mp h))
      (fun h ↦ hx₁₂ (mul_right_cancel₀ (inv_ne_zero hx₃) h)) hys hyt
  have hopt := optimal_three_zero_of_no_weight_three (p := 5) (m := 1) (by decide) (by decide)
    (by decide) (E := ZMod 5) (by simp) hβ (t := (2 : ZMod 4)) (by decide) hts ht_card hno3
  exact ⟨hβ, hopt.1, hopt.2.1, hopt.2.2, by omega⟩

/-- Counterexample 2 to the `"only if"` direction of Theorem 3.11: for `p = 13`, `m = 1`, `r = 1`,
`s = 7`, and `t = 2`, the cyclic code `C_13(0, 7, 2)` over `ZMod 13` (with primitive `12`-th root
`β = 2`) has optimal parameters `[12, 9, 4]` even though `¬ 4 ∣ 1`. -/
theorem theorem_3_11_only_if_counterexample_p13_m1 :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let s : ZMod (13 ^ 1 - 1) := (((13 ^ 1 + 1) / 2 : ℕ) : ZMod (13 ^ 1 - 1))
    let t : ZMod (13 ^ 1 - 1) := ((1 * (13 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod (13 ^ 1 - 1))
    let β : ZMod 13 := 2
    let C := cyclicCodeOfZeroSet (p := 13) β {0, s, t}
    IsPrimitiveRoot β (13 ^ 1 - 1) ∧
      Module.finrank (ZMod 13) C = 13 ^ 1 - 2 * 1 - 2 ∧
      (C : Set (Fin (13 ^ 1 - 1) → ZMod 13)).hammingMinDist = 4 ∧
      IsDistanceOptimal C ∧
      ¬ ((13 % 4 = 1 ∧ 4 ∣ 1) ∨ (13 % 4 = 3 ∧ 8 ∣ 1)) := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hβ : IsPrimitiveRoot (2 : ZMod 13) (13 ^ 1 - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hmod : l % 12 = 0 := by
      have hpow_mod : (2 : ZMod 13) ^ (l % 12) = 1 := by
        rw [← Nat.div_add_mod l 12, pow_add, pow_mul, show (2 : ZMod 13) ^ 12 = 1 by decide,
          one_pow, one_mul] at hl; exact hl
      have hfin : ∀ r : Fin 12, (2 : ZMod 13) ^ (r : ℕ) = 1 → (r : ℕ) = 0 := by decide
      exact hfin ⟨l % 12, Nat.mod_lt l (by decide)⟩ hpow_mod
    exact Nat.dvd_of_mod_eq_zero hmod
  have hts : ((1 * (13 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod 12) ∉
      cyclotomicCoset 12 13 (((13 ^ 1 + 1) / 2 : ℕ) : ZMod 12) := by
    intro hmem; obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp hmem
    have h13 : ((13 : ℕ) : ZMod 12) = 1 := by decide
    rw [h13, one_pow, mul_one] at hk; revert hk; decide
  have ht_card : #(cyclotomicCoset 12 13 ((1 * (13 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod 12)) = 1 := by
    have h13 : ((13 : ℕ) : ZMod 12) = 1 := by decide
    have hsub : cyclotomicCoset 12 13 ((1 * (13 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod 12) = {2} := by
      ext x; rw [ZMod.mem_cyclotomicCoset, Finset.mem_singleton]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨0, by simp [hx]⟩⟩
      rw [h13, one_pow, mul_one] at hk; exact hk
    rw [hsub, Finset.card_singleton]
  have hno3 : ∀ (d₂ d₃ x₁ x₂ x₃ : ZMod 13),
      d₂ ≠ 0 → d₃ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      1 + algebraMap (ZMod 13) (ZMod 13) d₂ + algebraMap (ZMod 13) (ZMod 13) d₃ = 0 →
      x₁ ^ ((13 ^ 1 + 1) / 2) +
        algebraMap (ZMod 13) (ZMod 13) d₂ * x₂ ^ ((13 ^ 1 + 1) / 2) +
        algebraMap (ZMod 13) (ZMod 13) d₃ * x₃ ^ ((13 ^ 1 + 1) / 2) = 0 →
      x₁ ^ ((1 * (13 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod (13 ^ 1 - 1)).val +
        algebraMap (ZMod 13) (ZMod 13) d₂ *
          x₂ ^ ((1 * (13 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod (13 ^ 1 - 1)).val +
        algebraMap (ZMod 13) (ZMod 13) d₃ *
          x₃ ^ ((1 * (13 ^ 1 - 1) / 4 - 1 : ℕ) : ZMod (13 ^ 1 - 1)).val = 0 → False := by
    intro d₂ d₃ x₁ x₂ x₃ hd₂ hd₃ _ _ hx₃ hx₁₂ hx₁₃ hx₂₃ h1d hsd htd
    change 1 + d₂ + d₃ = 0 at h1d
    change x₁ ^ 7 + d₂ * x₂ ^ 7 + d₃ * x₃ ^ 7 = 0 at hsd
    change x₁ ^ 2 + d₂ * x₂ ^ 2 + d₃ * x₃ ^ 2 = 0 at htd
    set y₁ : ZMod 13 := x₁ * x₃⁻¹; set y₂ : ZMod 13 := x₂ * x₃⁻¹
    have hd₃_eq : d₃ = -1 - d₂ := by linear_combination h1d
    have hys : y₁ ^ 7 + d₂ * y₂ ^ 7 + (-1 - d₂) = 0 := by
      have hmul : (y₁ ^ 7 + d₂ * y₂ ^ 7 + (-1 - d₂)) * x₃ ^ 7 = 0 := by
        calc (y₁ ^ 7 + d₂ * y₂ ^ 7 + (-1 - d₂)) * x₃ ^ 7
            = (x₁ * (x₃⁻¹ * x₃)) ^ 7 + d₂ * (x₂ * (x₃⁻¹ * x₃)) ^ 7 +
                (-1 - d₂) * x₃ ^ 7 := by dsimp [y₁, y₂]; ring
          _ = x₁ ^ 7 + d₂ * x₂ ^ 7 + d₃ * x₃ ^ 7 := by
              rw [inv_mul_cancel₀ hx₃, mul_one, mul_one, ← hd₃_eq]
          _ = 0 := hsd
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 7 hx₃)
    have hyt : y₁ ^ 2 + d₂ * y₂ ^ 2 + (-1 - d₂) = 0 := by
      have hmul : (y₁ ^ 2 + d₂ * y₂ ^ 2 + (-1 - d₂)) * x₃ ^ 2 = 0 := by
        calc (y₁ ^ 2 + d₂ * y₂ ^ 2 + (-1 - d₂)) * x₃ ^ 2
            = (x₁ * (x₃⁻¹ * x₃)) ^ 2 + d₂ * (x₂ * (x₃⁻¹ * x₃)) ^ 2 +
                (-1 - d₂) * x₃ ^ 2 := by dsimp [y₁, y₂]; ring
          _ = x₁ ^ 2 + d₂ * x₂ ^ 2 + d₃ * x₃ ^ 2 := by
              rw [inv_mul_cancel₀ hx₃, mul_one, mul_one, ← hd₃_eq]
          _ = 0 := htd
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hx₃)
    have hy₁_ne1 : y₁ ≠ 1 := fun h ↦ hx₁₃ ((mul_inv_eq_one₀ hx₃).mp h)
    have hy₂_ne1 : y₂ ≠ 1 := fun h ↦ hx₂₃ ((mul_inv_eq_one₀ hx₃).mp h)
    have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hx₁₂ (mul_right_cancel₀ (inv_ne_zero hx₃) h)
    have hy₂_sq : y₂ ^ 2 ≠ 1 := fun h ↦ by
      have hy₁_sq : y₁ ^ 2 = 1 := by
        have h1 : y₁ ^ 2 - 1 = 0 := by rw [h] at hyt; linear_combination hyt
        exact sub_eq_zero.mp h1
      have hy₁_m1 : y₁ = -1 := by
        have hfac : (y₁ - 1) * (y₁ + 1) = 0 := by linear_combination hy₁_sq
        exact eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hy₁_ne1))
      have hy₂_m1 : y₂ = -1 := by
        have hfac : (y₂ - 1) * (y₂ + 1) = 0 := by linear_combination h
        exact eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hy₂_ne1))
      exact hy₁₂ (hy₁_m1.trans hy₂_m1.symm)
    have hy₁_neg : y₁ ≠ -y₂ := fun h ↦ by
      have hfac : (1 + d₂) * (y₂ ^ 2 - 1) = 0 := by
        rw [h, neg_sq] at hyt; linear_combination hyt
      have h1d2 : 1 + d₂ = 0 := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy₂_sq)
      exact hd₃ (by linear_combination hd₃_eq - h1d2)
    have hd2_2 : d₂ * (y₂ ^ 2 - 1) = 1 - y₁ ^ 2 := by linear_combination hyt
    have hd2_7 : d₂ * (y₂ ^ 7 - 1) = 1 - y₁ ^ 7 := by linear_combination hys
    have hcross : d₂ * ((1 - y₁ ^ 7) * (y₂ ^ 2 - 1) - (1 - y₁ ^ 2) * (y₂ ^ 7 - 1)) = 0 := by
      calc d₂ * ((1 - y₁ ^ 7) * (y₂ ^ 2 - 1) - (1 - y₁ ^ 2) * (y₂ ^ 7 - 1))
          = (d₂ * (y₂ ^ 2 - 1)) * (1 - y₁ ^ 7) - (d₂ * (y₂ ^ 7 - 1)) * (1 - y₁ ^ 2) := by ring
        _ = (1 - y₁ ^ 2) * (1 - y₁ ^ 7) - (1 - y₁ ^ 7) * (1 - y₁ ^ 2) := by rw [hd2_2, hd2_7]
        _ = 0 := by ring
    have hcross_eq : (1 - y₁ ^ 7) * (y₂ ^ 2 - 1) = (1 - y₁ ^ 2) * (y₂ ^ 7 - 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hd₂)
    have hsys : ∀ a b : Fin 13,
        ((a : ℕ) : ZMod 13) ≠ 1 → ((b : ℕ) : ZMod 13) ≠ 1 →
        ((a : ℕ) : ZMod 13) ≠ ((b : ℕ) : ZMod 13) →
        ((a : ℕ) : ZMod 13) ≠ -((b : ℕ) : ZMod 13) →
        ((b : ℕ) : ZMod 13) ^ 2 ≠ 1 →
        (1 - ((a : ℕ) : ZMod 13) ^ 7) * (((b : ℕ) : ZMod 13) ^ 2 - 1) ≠
          (1 - ((a : ℕ) : ZMod 13) ^ 2) * (((b : ℕ) : ZMod 13) ^ 7 - 1) := by decide
    have hne := hsys ⟨y₁.val, y₁.val_lt⟩ ⟨y₂.val, y₂.val_lt⟩
    simp only [ZMod.natCast_zmod_val] at hne
    exact hne hy₁_ne1 hy₂_ne1 hy₁₂ hy₁_neg hy₂_sq hcross_eq
  have hopt := optimal_three_zero_of_no_weight_three (p := 13) (m := 1) (by decide) (by decide)
    (by decide) (E := ZMod 13) (by simp) hβ (t := (2 : ZMod 12)) (by decide) hts ht_card hno3
  exact ⟨hβ, hopt.1, hopt.2.1, hopt.2.2, by omega⟩

/-- Counterexample 3 to the `"only if"` direction of Theorem 3.11 (showing necessity also fails
for `m > 2`): for `p = 5`, `m = 3`, `r = 1`, `s = 63`, and `t = 30`, the cyclic code
`C_5(0, 63, 30)` over `GaloisField 5 3` has optimal parameters `[124, 117, 4]` even though
`¬ 4 ∣ 3`. -/
theorem theorem_3_11_only_if_counterexample_p5_m3 :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 5) E) (β : E),
      let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
      Fintype.card E = 5 ^ 3 ∧
        IsPrimitiveRoot β (5 ^ 3 - 1) ∧
        (let s : ZMod (5 ^ 3 - 1) := (((5 ^ 3 + 1) / 2 : ℕ) : ZMod (5 ^ 3 - 1))
        let t : ZMod (5 ^ 3 - 1) := ((1 * (5 ^ 3 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 3 - 1))
        let C := cyclicCodeOfZeroSet (p := 5) β {0, s, t}
        Module.finrank (ZMod 5) C = 5 ^ 3 - 2 * 3 - 2 ∧
          (C : Set (Fin (5 ^ 3 - 1) → ZMod 5)).hammingMinDist = 4 ∧
          IsDistanceOptimal C ∧
          ¬ ((5 % 4 = 1 ∧ 4 ∣ 3) ∨ (5 % 4 = 3 ∧ 8 ∣ 3))) := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let E := GaloisField 5 3
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 5 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 5 3 (by decide)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf (g : E) = 5 ^ 3 - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg,
      Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hβ : IsPrimitiveRoot (g : E) (5 ^ 3 - 1) := IsPrimitiveRoot.iff_orderOf.mpr hord
  have hts : ((1 * (5 ^ 3 - 1) / 4 - 1 : ℕ) : ZMod 124) ∉
      cyclotomicCoset 124 5 (((5 ^ 3 + 1) / 2 : ℕ) : ZMod 124) := by
    intro hmem; obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp hmem
    set j := k % 3; have hj_lt : j < 3 := Nat.mod_lt k (by decide)
    have h53 : ((5 : ℕ) : ZMod 124) ^ 3 = 1 := by decide
    have hkj : (30 : ZMod 124) = (63 : ZMod 124) * ((5 : ℕ) : ZMod 124) ^ j := by
      have hk' : (30 : ZMod 124) = (63 : ZMod 124) * ((5 : ℕ) : ZMod 124) ^ k := hk
      rw [hk', ← Nat.div_add_mod k 3, pow_add, pow_mul, h53, one_pow, one_mul]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with hj | hj | hj <;> rw [hj] at hkj <;>
      revert hkj <;> decide
  have ht_card : #(cyclotomicCoset 124 5 ((1 * (5 ^ 3 - 1) / 4 - 1 : ℕ) : ZMod 124)) = 3 := by
    change #(cyclotomicCoset (5 ^ 3 - 1) 5 ((30 : ℕ) : ZMod (5 ^ 3 - 1))) = 3
    exact lemma_2_2_card_cyclotomicCoset_of_lt (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hno3 : ∀ (d₂ d₃ : ZMod 5) (x₁ x₂ x₃ : E),
      d₂ ≠ 0 → d₃ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      1 + algebraMap (ZMod 5) E d₂ + algebraMap (ZMod 5) E d₃ = 0 →
      x₁ ^ ((5 ^ 3 + 1) / 2) +
        algebraMap (ZMod 5) E d₂ * x₂ ^ ((5 ^ 3 + 1) / 2) +
        algebraMap (ZMod 5) E d₃ * x₃ ^ ((5 ^ 3 + 1) / 2) = 0 →
      x₁ ^ ((1 * (5 ^ 3 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 3 - 1)).val +
        algebraMap (ZMod 5) E d₂ *
          x₂ ^ ((1 * (5 ^ 3 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 3 - 1)).val +
        algebraMap (ZMod 5) E d₃ *
          x₃ ^ ((1 * (5 ^ 3 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 3 - 1)).val = 0 → False := by
    intro d₂ d₃ x₁ x₂ x₃ hd₂ hd₃ hx₁ hx₂ hx₃ _ hx₁₃ _ h1d hsd htd
    have hcharE : CharP E 5 := charP_of_algebra_zmod
    have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five (p := 5) le_rfl
    have ht_val : ((1 * (5 ^ 3 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 3 - 1)).val = 30 := rfl
    rw [ht_val] at htd
    set y₁ : E := x₁ * x₃⁻¹; set y₂ : E := x₂ * x₃⁻¹
    have hy₁ : y₁ ≠ 0 := mul_ne_zero hx₁ (inv_ne_zero hx₃)
    have hy₂ : y₂ ≠ 0 := mul_ne_zero hx₂ (inv_ne_zero hx₃)
    have hy₁_ne1 : y₁ ≠ 1 := fun h ↦ hx₁₃ ((mul_inv_eq_one₀ hx₃).mp h)
    set D₂ := algebraMap (ZMod 5) E d₂; set D₃ := algebraMap (ZMod 5) E d₃
    have hD₃ : D₃ ≠ 0 := algebraMap_zmod_ne_zero hd₃
    have hD₂_pow5 : D₂ ^ 5 = D₂ := by simpa using algebraMap_zmod_pow_prime_pow d₂ 1
    have hD₃_pow5 : D₃ ^ 5 = D₃ := by simpa using algebraMap_zmod_pow_prime_pow d₃ 1
    have hys : y₁ ^ ((5 ^ 3 + 1) / 2) + D₂ * y₂ ^ ((5 ^ 3 + 1) / 2) + D₃ = 0 := by
      have hmul : (y₁ ^ 63 + D₂ * y₂ ^ 63 + D₃) * x₃ ^ 63 = 0 := by
        calc (y₁ ^ 63 + D₂ * y₂ ^ 63 + D₃) * x₃ ^ 63
            = (x₁ * (x₃⁻¹ * x₃)) ^ 63 + D₂ * (x₂ * (x₃⁻¹ * x₃)) ^ 63 + D₃ * x₃ ^ 63 := by
              dsimp [y₁, y₂]; ring
          _ = x₁ ^ 63 + D₂ * x₂ ^ 63 + D₃ * x₃ ^ 63 := by rw [inv_mul_cancel₀ hx₃, mul_one, mul_one]
          _ = 0 := hsd
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 63 hx₃)
    have hyt30 : y₁ ^ 30 + D₂ * y₂ ^ 30 + D₃ = 0 := by
      have hmul : (y₁ ^ 30 + D₂ * y₂ ^ 30 + D₃) * x₃ ^ 30 = 0 := by
        calc (y₁ ^ 30 + D₂ * y₂ ^ 30 + D₃) * x₃ ^ 30
            = (x₁ * (x₃⁻¹ * x₃)) ^ 30 + D₂ * (x₂ * (x₃⁻¹ * x₃)) ^ 30 + D₃ * x₃ ^ 30 := by
              dsimp [y₁, y₂]; ring
          _ = x₁ ^ 30 + D₂ * x₂ ^ 30 + D₃ * x₃ ^ 30 := by rw [inv_mul_cancel₀ hx₃, mul_one, mul_one]
          _ = 0 := htd
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 30 hx₃)
    have hyt6 : y₁ ^ 6 + D₂ * y₂ ^ 6 + D₃ = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 5)
      calc (y₁ ^ 6 + D₂ * y₂ ^ 6 + D₃) ^ 5
          = (y₁ ^ 6) ^ 5 + (D₂ * y₂ ^ 6) ^ 5 + D₃ ^ 5 := by rw [add_pow_char, add_pow_char]
        _ = y₁ ^ 30 + D₂ ^ 5 * y₂ ^ 30 + D₃ ^ 5 := by
            rw [mul_pow D₂ (y₂ ^ 6) 5, ← pow_mul y₁ 6 5, ← pow_mul y₂ 6 5]
        _ = y₁ ^ 30 + D₂ * y₂ ^ 30 + D₃ := by rw [hD₂_pow5, hD₃_pow5]
        _ = 0 := hyt30
    rw [pow_add_one_div_two_eq_quadraticChar_mul hring hcard y₁,
      pow_add_one_div_two_eq_quadraticChar_mul hring hcard y₂] at hys
    set μ₁ : E := (quadraticChar E y₁ : E); set μ₂ : E := (quadraticChar E y₂ : E)
    have hμ₁_sq : μ₁ ^ 2 = 1 := by rcases quadraticChar_dichotomy hy₁ with h | h <;> simp [μ₁, h]
    have hμ₂_sq : μ₂ ^ 2 = 1 := by rcases quadraticChar_dichotomy hy₂ with h | h <;> simp [μ₂, h]
    have hμ₁_pow5 : μ₁ ^ 5 = μ₁ := by
      calc μ₁ ^ 5 = (μ₁ ^ 2) ^ 2 * μ₁ := by ring
        _ = μ₁ := by rw [hμ₁_sq, one_pow, one_mul]
    have hD₂y₂ : D₂ * y₂ = -μ₂ * (μ₁ * y₁ + D₃) := by
      calc D₂ * y₂ = μ₂ ^ 2 * (D₂ * y₂) := by rw [hμ₂_sq, one_mul]
        _ = μ₂ * (D₂ * (μ₂ * y₂)) := by ring
        _ = μ₂ * (-(μ₁ * y₁ + D₃)) := by congr 1; linear_combination hys
        _ = -μ₂ * (μ₁ * y₁ + D₃) := by ring
    have hpow6_sum : D₂ * y₁ ^ 6 + (μ₁ * y₁ + D₃) ^ 6 + D₂ * D₃ = 0 := by
      have hD₂_pow6 : D₂ ^ 6 = D₂ ^ 2 := by rw [pow_succ, hD₂_pow5, sq]
      have hnegμ₂ : (-μ₂) ^ 6 = 1 := by
        calc (-μ₂) ^ 6 = (μ₂ ^ 2) ^ 3 := by ring
          _ = 1 := by rw [hμ₂_sq, one_pow]
      have hsub6 : (-μ₂ * (μ₁ * y₁ + D₃)) ^ 6 = (μ₁ * y₁ + D₃) ^ 6 := by
        rw [mul_pow, hnegμ₂, one_mul]
      have hmul6 : (D₂ * y₂) ^ 6 = D₂ ^ 6 * y₂ ^ 6 := mul_pow D₂ y₂ 6
      calc D₂ * y₁ ^ 6 + (μ₁ * y₁ + D₃) ^ 6 + D₂ * D₃
          = D₂ * y₁ ^ 6 + (D₂ * y₂) ^ 6 + D₂ * D₃ := by rw [← hsub6, ← hD₂y₂]
        _ = D₂ * y₁ ^ 6 + D₂ ^ 2 * y₂ ^ 6 + D₂ * D₃ := by rw [hmul6, hD₂_pow6]
        _ = D₂ * (y₁ ^ 6 + D₂ * y₂ ^ 6 + D₃) := by ring
        _ = 0 := by rw [hyt6, mul_zero]
    have hpow5_sub : (y₁ - μ₁) ^ 5 = y₁ ^ 5 - μ₁ := by
      rw [sub_eq_add_neg, add_pow_char, neg_pow, (by decide : Odd 5).neg_one_pow, hμ₁_pow5]
      ring
    have hpow5_sum : (μ₁ * y₁ + D₃) ^ 5 = μ₁ * y₁ ^ 5 + D₃ := by
      rw [add_pow_char, mul_pow, hμ₁_pow5, hD₃_pow5]
    have hfac6 : -D₃ * (y₁ - μ₁) ^ 6 = 0 := by
      have hD₂_sub : D₂ = -1 - D₃ := by linear_combination h1d
      calc -D₃ * (y₁ - μ₁) ^ 6
          = -D₃ * ((y₁ - μ₁) ^ 5 * (y₁ - μ₁)) := by rw [pow_succ]
        _ = -D₃ * ((y₁ ^ 5 - μ₁) * (y₁ - μ₁)) := by rw [hpow5_sub]
        _ = (-D₃ * y₁ ^ 6 + μ₁ * D₃ * y₁ ^ 5 + μ₁ * D₃ * y₁ - μ₁ ^ 2 * D₃) := by ring
        _ = (-1 - D₃) * y₁ ^ 6 + (μ₁ ^ 2 * y₁ ^ 6 + μ₁ * D₃ * y₁ ^ 5 + μ₁ * D₃ * y₁ + D₃ ^ 2) +
              (-1 - D₃) * D₃ := by rw [hμ₁_sq]; ring
        _ = D₂ * y₁ ^ 6 + (μ₁ * y₁ ^ 5 + D₃) * (μ₁ * y₁ + D₃) + D₂ * D₃ := by rw [hD₂_sub]; ring
        _ = D₂ * y₁ ^ 6 + (μ₁ * y₁ + D₃) ^ 6 + D₂ * D₃ := by rw [← hpow5_sum, ← pow_succ]
        _ = 0 := hpow6_sum
    have hy₁_eq : y₁ = μ₁ :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp hfac6).resolve_left (neg_ne_zero.mpr hD₃)))
    rcases quadraticChar_dichotomy hy₁ with h1 | hm1
    · dsimp only [μ₁] at hy₁_eq; rw [h1, Int.cast_one] at hy₁_eq; exact hy₁_ne1 hy₁_eq
    · dsimp only [μ₁] at hy₁_eq; rw [hm1, Int.cast_neg, Int.cast_one] at hy₁_eq
      have hqc_neg1 : quadraticChar E (-1 : E) = 1 := by
        have hqc := quadraticChar_eq_pow_of_char_ne_two' hring (-1 : E)
        rw [hcard, show 5 ^ 3 / 2 = 2 * 31 by decide, pow_mul, neg_one_sq, one_pow] at hqc
        rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : E) ≠ 0)) with h | h
        · exact h
        · rw [h, Int.cast_neg, Int.cast_one] at hqc
          exact absurd (by linear_combination -hqc : (2 : E) = 0)
            (two_ne_zero_of_ge_five (p := 5) le_rfl)
      rw [hy₁_eq, hqc_neg1] at hm1; omega
  have hopt := optimal_three_zero_of_no_weight_three (p := 5) (m := 3) (by decide) (by decide)
    (by decide) hcard hβ (t := ((1 * (5 ^ 3 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 3 - 1))) (by decide)
    hts ht_card hno3
  exact ⟨E, inferInstance, inferInstance, inferInstance, (g : E), hcard, hβ, hopt.1, hopt.2.1,
    hopt.2.2, by omega⟩

private lemma ulift_isPrimitiveRoot.{u} {E : Type} [Field E] {n : ℕ} {β : E}
    (hβ : IsPrimitiveRoot β n) :
    IsPrimitiveRoot (ULift.up.{u} β) n :=
  let f : E →* ULift.{u} E :=
    { toFun := ULift.up, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  hβ.map_of_injective (f := f) ULift.up_injective

private lemma ulift_cyclicCodeOfZeroSet.{u} {p : ℕ} [Fact (Nat.Prime p)]
    {E : Type} [Field E] [Algebra (ZMod p) E] {n : ℕ} (β : E) (J : Finset (ZMod n)) :
    cyclicCodeOfZeroSet (p := p) (ULift.up.{u} β) J = cyclicCodeOfZeroSet (p := p) β J := by
  let e : E ≃ₐ[ZMod p] ULift.{u} E :=
    { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  rw [cyclicCodeOfZeroSet_def, cyclicCodeOfZeroSet_def, zeroSetGenPoly_def, zeroSetGenPoly_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change minpoly (ZMod p) ((e β) ^ j.val) = minpoly (ZMod p) (β ^ j.val)
  rw [← map_pow, minpoly.algEquiv_eq]

/-- Refutation of the universal `"if and only if"` statement of Theorem 3.11 with explicit
exact-division and parameter-range guards (`4 ∣ p^m - 1`, `2 ≤ t ≤ p^m - 2`). -/
theorem not_theorem_3_11_well_defined_iff.{u} :
    ¬ (∀ {p m r : ℕ} [Fact (Nat.Prime p)], 5 ≤ p → 1 ≤ m → (r = 1 ∨ r = 3) →
      4 ∣ p ^ m - 1 → 2 ≤ r * (p ^ m - 1) / 4 - 1 → r * (p ^ m - 1) / 4 - 1 ≤ p ^ m - 2 →
      ∀ {E : Type u} [Field E] [Fintype E] [Algebra (ZMod p) E],
        Fintype.card E = p ^ m →
        ∀ {β : E}, IsPrimitiveRoot β (p ^ m - 1) →
          let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
          let t : ZMod (p ^ m - 1) := ((r * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
          let C := cyclicCodeOfZeroSet (p := p) β {0, s, t}
          ((Module.finrank (ZMod p) C = p ^ m - 2 * m - 2 ∧
            (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 4 ∧
            IsDistanceOptimal C) ↔
            ((p % 4 = 1 ∧ 4 ∣ m) ∨ (p % 4 = 3 ∧ 8 ∣ m)))) := by
  intro h
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hβ, hdim, hdist, hopt, hnot⟩ := theorem_3_11_only_if_counterexample_p5_m1
  have hiff := h (p := 5) (m := 1) (r := 3) (by decide) (by decide) (Or.inr rfl)
    (by decide) (by decide) (by decide) (E := ULift.{u} (ZMod 5))
    (by simp) (β := ULift.up.{u} (2 : ZMod 5)) (ulift_isPrimitiveRoot hβ)
  dsimp only at hiff
  rw [ulift_cyclicCodeOfZeroSet] at hiff
  exact hnot (hiff.mp ⟨hdim, hdist, hopt⟩)

/-- Refutation of the universal `"if and only if"` statement of Theorem 3.11 even with the
additional restriction `2 < m` alongside exact-division and parameter-range guards. -/
theorem not_theorem_3_11_well_defined_m_gt_two_iff.{u} :
    ¬ (∀ {p m r : ℕ} [Fact (Nat.Prime p)], 5 ≤ p → 2 < m → (r = 1 ∨ r = 3) →
      4 ∣ p ^ m - 1 → 2 ≤ r * (p ^ m - 1) / 4 - 1 → r * (p ^ m - 1) / 4 - 1 ≤ p ^ m - 2 →
      ∀ {E : Type u} [Field E] [Fintype E] [Algebra (ZMod p) E],
        Fintype.card E = p ^ m →
        ∀ {β : E}, IsPrimitiveRoot β (p ^ m - 1) →
          let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
          let t : ZMod (p ^ m - 1) := ((r * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
          let C := cyclicCodeOfZeroSet (p := p) β {0, s, t}
          ((Module.finrank (ZMod p) C = p ^ m - 2 * m - 2 ∧
            (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 4 ∧
            IsDistanceOptimal C) ↔
            ((p % 4 = 1 ∧ 4 ∣ m) ∨ (p % 4 = 3 ∧ 8 ∣ m)))) := by
  intro h
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨E, _, _, _, β, hcard, hβ, hdim, hdist, hopt, hnot⟩ :=
    theorem_3_11_only_if_counterexample_p5_m3
  have hiff := h (p := 5) (m := 3) (r := 1) (by decide) (by decide) (Or.inl rfl)
    (by decide) (by decide) (by decide) (E := ULift.{u} E)
    (by simpa using hcard) (β := ULift.up.{u} β) (ulift_isPrimitiveRoot hβ)
  dsimp only at hiff
  rw [ulift_cyclicCodeOfZeroSet] at hiff
  exact hnot (hiff.mp ⟨hdim, hdist, hopt⟩)

/-- Refutation of the literal universal `"if and only if"` statement of Theorem 3.11. -/
theorem not_theorem_3_11_literal_iff.{u} :
    ¬ (∀ {p m r : ℕ} [Fact (Nat.Prime p)], 5 ≤ p → 1 ≤ m → (r = 1 ∨ r = 3) →
      ∀ {E : Type u} [Field E] [Fintype E] [Algebra (ZMod p) E],
        Fintype.card E = p ^ m →
        ∀ {β : E}, IsPrimitiveRoot β (p ^ m - 1) →
          let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
          let t : ZMod (p ^ m - 1) := ((r * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
          let C := cyclicCodeOfZeroSet (p := p) β {0, s, t}
          ((Module.finrank (ZMod p) C = p ^ m - 2 * m - 2 ∧
            (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 4 ∧
            IsDistanceOptimal C) ↔
            ((p % 4 = 1 ∧ 4 ∣ m) ∨ (p % 4 = 3 ∧ 8 ∣ m)))) := by
  intro h
  refine not_theorem_3_11_well_defined_iff.{u} ?_
  intro p m r _ h5 hm1 hr _ _ _ E _ _ _ hcard β hβ
  exact h h5 hm1 hr hcard hβ

/-- Non-vacuity witness for the standing and repaired hypotheses of Theorem 3.11:
`GaloisField 5 4` (`p = 5`, `m = 4`, `r = 1`) admits a primitive `(5^4 - 1)`-th root of unity
producing a `[624, 615, 4]` distance-optimal cyclic code. -/
theorem theorem_3_11_standing_nonvacuity :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 5) E) (β : E),
      let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
      Fintype.card E = 5 ^ 4 ∧
        IsPrimitiveRoot β (5 ^ 4 - 1) ∧
        (let s : ZMod (5 ^ 4 - 1) := (((5 ^ 4 + 1) / 2 : ℕ) : ZMod (5 ^ 4 - 1))
        let t : ZMod (5 ^ 4 - 1) := ((1 * (5 ^ 4 - 1) / 4 - 1 : ℕ) : ZMod (5 ^ 4 - 1))
        let C := cyclicCodeOfZeroSet (p := 5) β {0, s, t}
        Module.finrank (ZMod 5) C = 5 ^ 4 - 2 * 4 - 2 ∧
          (C : Set (Fin (5 ^ 4 - 1) → ZMod 5)).hammingMinDist = 4 ∧
          IsDistanceOptimal C) := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let E := GaloisField 5 4
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 5 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 5 4 (by decide)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf (g : E) = 5 ^ 4 - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg,
      Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hβ : IsPrimitiveRoot (g : E) (5 ^ 4 - 1) := IsPrimitiveRoot.iff_orderOf.mpr hord
  exact ⟨E, inferInstance, inferInstance, inferInstance, (g : E), hcard, hβ,
    theorem_3_11_optimal_code_sufficient (by decide) (by decide) (Or.inl rfl)
      (Or.inl ⟨by decide, by decide⟩) hcard hβ⟩

/-- **Remark 3**: for an odd prime `p ≥ 5` and `m ≥ 4` with `4 ∣ m`, the exponents
`t₁ = (p^m - 1)/4 - 1` and `t₂ = 3*(p^m - 1)/4 - 1` lie in distinct `p`-cyclotomic cosets modulo
`p^m - 1`. -/
theorem remark_3_distinct_cosets {p m : ℕ} (hp_prime : Nat.Prime p) (hp : 5 ≤ p) (hm : 4 ≤ m)
    (hm4 : 4 ∣ m) :
    let t₁ : ZMod (p ^ m - 1) := (((p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
    let t₂ : ZMod (p ^ m - 1) := ((3 * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
    t₁ ∉ cyclotomicCoset (p ^ m - 1) p t₂ ∧
      Disjoint (cyclotomicCoset (p ^ m - 1) p t₁) (cyclotomicCoset (p ^ m - 1) p t₂) := by
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hP_ge : 5 ^ 4 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 4) (Nat.pow_le_pow_right (by omega) hm)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime p (p ^ m - 1) := coprime_prime_pow_sub_one' hp_prime (by omega)
  have h4 : 4 ∣ p ^ m - 1 := four_dvd_pow_sub_one_of_even hp_odd (hm4.even (by decide))
  set u := (p ^ m - 1) / 4; have h4u : p ^ m - 1 = 4 * u := by omega
  have ht₁_eq : (p ^ m - 1) / 4 - 1 = u - 1 := rfl
  have ht₂_eq : 3 * (p ^ m - 1) / 4 - 1 = 3 * u - 1 := by
    rw [h4u, show 3 * (4 * u) / 4 = 3 * u by omega]
  have hnot_mem : (((p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1)) ∉
      cyclotomicCoset (p ^ m - 1) p ((3 * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1)) := by
    rw [ht₁_eq, ht₂_eq]; intro hmem
    obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp hmem
    set j := k % m; have hj_lt : j < m := Nat.mod_lt k (by omega)
    have hkj : ((u - 1 : ℕ) : ZMod (p ^ m - 1)) =
        ((3 * u - 1 : ℕ) : ZMod (p ^ m - 1)) * (p : ZMod (p ^ m - 1)) ^ j := by
      rw [hk, ← Nat.div_add_mod k m, pow_add, pow_mul,
        zmod_prime_pow_m_eq_one hp_prime.one_lt (by omega), one_pow, one_mul]
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · simp only [hj0, pow_zero, mul_one] at hkj
      have hdvd : p ^ m - 1 ∣ (3 * u - 1) - (u - 1) :=
        (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub (by omega), ← hkj, sub_self])
      have hle := Nat.le_of_dvd (by omega) hdvd; omega
    · have ht2_neg : ((3 * u - 1 : ℕ) : ZMod (p ^ m - 1)) = -((u + 1 : ℕ) : ZMod (p ^ m - 1)) := by
        have hsum : ((3 * u - 1 + (u + 1) : ℕ) : ZMod (p ^ m - 1)) = 0 := by
          rw [show 3 * u - 1 + (u + 1) = p ^ m - 1 by omega, ZMod.natCast_self]
        rw [Nat.cast_add] at hsum; exact eq_neg_of_add_eq_zero_left hsum
      have hzero : ((u - 1 + (u + 1) * p ^ j : ℕ) : ZMod (p ^ m - 1)) = 0 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hkj, ht2_neg]; ring
      have hdvd_u : u ∣ u - 1 + (u + 1) * p ^ j :=
        dvd_trans ⟨4, by rw [h4u, mul_comm]⟩ ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
      have hdecomp : u - 1 + (u + 1) * p ^ j = u * (p ^ j + 1) + (p ^ j - 1) := by
        have hpj1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp_prime.pos
        have heq1 : u * (p ^ j + 1) = u * p ^ j + u := by ring
        have heq2 : (u + 1) * p ^ j = u * p ^ j + p ^ j := by ring
        omega
      have hdvd_pj : u ∣ p ^ j - 1 := by
        rw [hdecomp] at hdvd_u
        exact (Nat.dvd_add_right (dvd_mul_right u (p ^ j + 1))).mp hdvd_u
      have hpj_le : p ^ j ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp_prime.pos (by omega)
      have hpm1_mul := pow_pred_mul_five_le hp (by omega : 1 ≤ m)
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hj_pos.ne' hp_prime.one_lt))
        hdvd_pj
      omega
  refine ⟨hnot_mem, ?_⟩
  rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop
    (((p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
    ((3 * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1)) with heq | hdisj
  · exact absurd ((ZMod.cyclotomicCoset_eq_iff_mem hcop).mp heq) hnot_mem
  · exact hdisj

private lemma three_mul_add_one_lt_pow {p m : ℕ} (hp : 5 ≤ p) (hm : 1 ≤ m) :
    3 * m + 1 < p ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; omega
    · have hk1 := ih hk
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      calc
        3 * (k + 1) + 1 = 3 * k + 1 + 3 := by ring
        _ < p ^ k + 3 := Nat.add_lt_add_right hk1 3
        _ < 5 * p ^ k := by omega
        _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
        _ = p ^ (k + 1) := (pow_succ' p k).symm

/-- **Remark 3 (distinct cyclic codes)**: for an odd prime `p ≥ 5` and `m ≥ 4` with `4 ∣ m`,
the cyclic codes `C_p(0, s, t₁)` and `C_p(0, s, t₂)` with `s = (p^m + 1)/2`,
`t₁ = (p^m - 1)/4 - 1`, and `t₂ = 3*(p^m - 1)/4 - 1` are distinct. -/
theorem remark_3_distinct_codes {p m : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (hm : 4 ≤ m)
    (hm4 : 4 ∣ m) {E : Type*} [Field E] [Finite E] [Algebra (ZMod p) E]
    {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1)) :
    let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    let t₁ : ZMod (p ^ m - 1) := (((p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
    let t₂ : ZMod (p ^ m - 1) := ((3 * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
    cyclicCodeOfZeroSet (p := p) β {0, s, t₁} ≠ cyclicCodeOfZeroSet (p := p) β {0, s, t₂} := by
  have hp_prime : Nat.Prime p := Fact.out
  have hP_ge : 5 ^ 4 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 4) (Nat.pow_le_pow_right (by omega) hm)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime p (p ^ m - 1) := coprime_prime_pow_sub_one' hp_prime (by omega)
  have halg : Algebra.IsAlgebraic (ZMod p) E := Algebra.IsAlgebraic.of_finite (ZMod p) E
  set s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
  set t₁ : ZMod (p ^ m - 1) := (((p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
  set t₂ : ZMod (p ^ m - 1) := ((3 * (p ^ m - 1) / 4 - 1 : ℕ) : ZMod (p ^ m - 1))
  obtain ⟨ht₁_card, ht₁s⟩ := lemma_3_10_coset_t hp_prime hp (by omega) hm4 (Or.inl rfl)
  have ht₁s' : t₁ ∉ cyclotomicCoset (p ^ m - 1) p s := by simpa [t₁, s] using ht₁s
  have ht₁_card' : #(cyclotomicCoset (p ^ m - 1) p t₁) = m := by simpa [t₁] using ht₁_card
  have hdistinct := (remark_3_distinct_cosets hp_prime hp hm hm4).1
  have hs_lt : (p ^ m + 1) / 2 < p ^ m - 1 := by omega
  have hs0 : s ≠ 0 := fun h0 ↦ by
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt, ZMod.val_zero] at this; omega
  have ht₁0 : t₁ ≠ 0 := fun h0 ↦ by
    rw [h0, ZMod.cyclotomicCoset_zero, Finset.card_singleton] at ht₁_card'; omega
  have hcoset0 : cyclotomicCoset (p ^ m - 1) p 0 = {0} := by simp
  have hdisj1 : (({0, s, t₁} : Finset (ZMod (p ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j := by
    have h0s : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p s := fun h ↦ by
      have h1 := (ZMod.mem_cyclotomicCoset_comm hcop).mp h
      rw [hcoset0, Finset.mem_singleton] at h1; exact hs0 h1
    have h0t : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p t₁ := fun h ↦ by
      have h1 := (ZMod.mem_cyclotomicCoset_comm hcop).mp h
      rw [hcoset0, Finset.mem_singleton] at h1; exact ht₁0 h1
    have hst : s ∉ cyclotomicCoset (p ^ m - 1) p t₁ := fun h ↦
      ht₁s' ((ZMod.mem_cyclotomicCoset_comm hcop).mp h)
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact h0s | exact h0t | exact hst | exact ht₁s' |
      rwa [hcoset0, Finset.mem_singleton]
  dsimp only
  intro heq
  change cyclicCodeOfZeroSet (p := p) β {0, s, t₁} =
    cyclicCodeOfZeroSet (p := p) β {0, s, t₂} at heq
  set g₂ := zeroSetGenPoly (p := p) β {0, s, t₂}
  have hdeg_lt : g₂.natDegree < p ^ m - 1 := by
    have hcos_le : ∀ γ : ZMod (p ^ m - 1), #(cyclotomicCoset (p ^ m - 1) p γ) ≤ m := fun γ ↦ by
      have hdvd1 := ZMod.card_cyclotomicCoset_dvd_orderOf hcop γ
      have hdvd2 := orderOf_dvd_of_pow_eq_one
        (zmod_prime_pow_m_eq_one hp_prime.one_lt (le_trans (by decide) hm))
      exact Nat.le_of_dvd (by omega) (hdvd1.trans hdvd2)
    have hsum_le : g₂.natDegree ≤ 3 * m := by
      calc g₂.natDegree
          ≤ ∑ j ∈ ({0, s, t₂} : Finset _), (minpoly (ZMod p) (β ^ j.val)).natDegree := by
            dsimp [g₂]; rw [zeroSetGenPoly_def]; exact Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _ ∈ ({0, s, t₂} : Finset _), m := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset (ZMod p) hβ j, ZMod.card]
            exact hcos_le j
        _ = ({0, s, t₂} : Finset _).card * m := by simp
        _ ≤ 3 * m := by
            refine Nat.mul_le_mul_right m ?_
            exact (Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have h3m_lt := three_mul_add_one_lt_pow hp (le_trans (by decide) hm)
    omega
  have hdeg_wbot : g₂.degree < ((p ^ m - 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg_lt)
  have hv_mem2 : polyToCodeword (p ^ m - 1) g₂ ∈ cyclicCodeOfZeroSet (p := p) β {0, s, t₂} := by
    rw [cyclicCodeOfZeroSet_def]
    exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg_wbot (dvd_refl g₂)
  have hv_mem1 : polyToCodeword (p ^ m - 1) g₂ ∈ cyclicCodeOfZeroSet (p := p) β {0, s, t₁} := by
    rwa [heq]
  have haeval_g₂ : aeval (β ^ t₁.val) g₂ = 0 := by
    have h0 := (mem_cyclicCodeOfZeroSet_iff (by omega) hβ hdisj1).mp hv_mem1 t₁ (by simp)
    rwa [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg_wbot] at h0
  dsimp [g₂] at haeval_g₂
  rw [zeroSetGenPoly_def, map_prod, Finset.prod_eq_zero_iff] at haeval_g₂
  obtain ⟨j, hj_mem, hj_zero⟩ := haeval_g₂
  have hint_t₁ : IsIntegral (ZMod p) (β ^ t₁.val) := Algebra.IsIntegral.isIntegral _
  have hint_j : IsIntegral (ZMod p) (β ^ j.val) := Algebra.IsIntegral.isIntegral _
  have hmp_eq : minpoly (ZMod p) (β ^ t₁.val) = minpoly (ZMod p) (β ^ j.val) :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hint_t₁) (minpoly.monic hint_j)
      ((minpoly.irreducible hint_t₁).associated_of_dvd (minpoly.irreducible hint_j)
        (minpoly.dvd (ZMod p) (β ^ t₁.val) hj_zero))
  have ht₁_in : t₁ ∈ cyclotomicCoset (p ^ m - 1) p j := by
    simpa only [ZMod.card] using
      (ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset (ZMod p) hβ).mp hmp_eq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
  rcases hj_mem with rfl | rfl | rfl
  · rw [hcoset0, Finset.mem_singleton] at ht₁_in; exact ht₁0 ht₁_in
  · exact ht₁s' ht₁_in
  · exact hdistinct ht₁_in

/-- **Remark 4**: when `p^m % 4 = 1`, `s = (p^m + 1)/2` is coprime to `p^m - 1` and satisfies
`s * s ≡ 1 [MOD p^m - 1]`. -/
theorem remark_4_s_inv_and_equivalence {p m : ℕ} (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hmod1 : p ^ m % 4 = 1) :
    let s := (p ^ m + 1) / 2
    Nat.Coprime s (p ^ m - 1) ∧ s * s ≡ 1 [MOD p ^ m - 1] := by
  have hP_ge : 5 ≤ p ^ m := le_trans hp (Nat.le_self_pow (by omega) p)
  set k := p ^ m / 4; have hP_eq : p ^ m = 4 * k + 1 := by omega
  set s := (p ^ m + 1) / 2; have hs_eq : s = 2 * k + 1 := by omega
  have hpm_eq : p ^ m - 1 = 4 * k := by omega
  have hsq : s * s = (p ^ m - 1) * (k + 1) + 1 := by rw [hs_eq, hpm_eq]; ring
  refine ⟨?_, ?_⟩
  · refine Nat.coprime_of_dvd fun d hd_prime hd_s hd_pm ↦ ?_
    have hd1 : d ∣ 1 := by
      have h1 : d ∣ s * s := dvd_mul_of_dvd_left hd_s s
      rw [hsq] at h1
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd_pm (k + 1))).mp h1
    exact hd_prime.not_dvd_one hd1
  · rw [hsq, Nat.ModEq, Nat.mul_add_mod_self_left]

/-- **Remark 4 (code equivalence)**: when `p^m % 4 = 1`, for any `t : ZMod (p^m - 1)` with
`t ≠ 0` and `t ∉ C_s`, `s⁻¹ = s` in `ZMod (p^m - 1)` and `C_p(0, s, t)` is Hamming-norm-preserving
linearly equivalent to `C_p(0, 1, t * s⁻¹)`. -/
theorem remark_4_code_equiv_one {p m : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hmod1 : p ^ m % 4 = 1) {E : Type*} [Field E] [Algebra (ZMod p) E]
    [Algebra.IsAlgebraic (ZMod p) E] {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1))
    {t : ZMod (p ^ m - 1)} (ht0 : t ≠ 0)
    (hts : t ∉ cyclotomicCoset (p ^ m - 1) p (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))) :
    let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    s⁻¹ = s ∧
      ∃ e : (cyclicCodeOfZeroSet (p := p) β {0, s, t}) ≃ₗ[ZMod p]
          (cyclicCodeOfZeroSet (p := p) β {0, 1, t * s⁻¹}),
        ∀ v, hammingNorm (e v).1 = hammingNorm v.1 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hP_ge : 5 ≤ p ^ m := le_trans hp (Nat.le_self_pow (by omega) p)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime p (p ^ m - 1) := coprime_prime_pow_sub_one' hp_prime hm
  obtain ⟨hcop_s, hsq_s⟩ := remark_4_s_inv_and_equivalence hp hm hmod1
  set s_nat := (p ^ m + 1) / 2
  set s : ZMod (p ^ m - 1) := (s_nat : ZMod (p ^ m - 1))
  have hs_unit : IsUnit s := (ZMod.isUnit_iff_coprime s_nat (p ^ m - 1)).mpr hcop_s
  have hs_sq : s * s = 1 := by
    have h1 := (ZMod.natCast_eq_natCast_iff (s_nat * s_nat) 1 (p ^ m - 1)).mpr hsq_s
    simpa [s, Nat.cast_mul, Nat.cast_one] using h1
  have hs_inv : s⁻¹ = s := by
    calc s⁻¹ = s⁻¹ * (s * s) := by rw [hs_sq, mul_one]
      _ = (s * s⁻¹) * s := by ring
      _ = 1 * s := by rw [ZMod.mul_inv_of_unit s hs_unit]
      _ = s := one_mul s
  have h10 : (1 : ZMod (p ^ m - 1)) ≠ 0 := fun h0 ↦ by
    have hdvd := (ZMod.natCast_eq_zero_iff 1 (p ^ m - 1)).mp (by simpa using h0)
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hs0 : s ≠ 0 := fun h0 ↦ h10 (by
    calc (1 : ZMod (p ^ m - 1)) = s * s := hs_sq.symm
      _ = 0 * s := by rw [h0]
      _ = 0 := zero_mul s)
  have ht_inv0 : t * s⁻¹ ≠ 0 := fun h ↦ ht0 (by
    calc t = (t * s⁻¹) * s := by rw [mul_assoc, hs_inv, hs_sq, mul_one]
      _ = 0 * s := by rw [h]
      _ = 0 := zero_mul s)
  have hcoset0 : cyclotomicCoset (p ^ m - 1) p 0 = {0} := by simp
  have ht_inv_not1 : t * s⁻¹ ∉ cyclotomicCoset (p ^ m - 1) p 1 := by
    intro hmem; obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp hmem
    refine hts (ZMod.mem_cyclotomicCoset.mpr ⟨k, ?_⟩)
    calc t = (t * s⁻¹) * s := by rw [mul_assoc, hs_inv, hs_sq, mul_one]
      _ = (1 * (p : ZMod (p ^ m - 1)) ^ k) * s := by rw [hk]
      _ = s * (p : ZMod (p ^ m - 1)) ^ k := by ring
  have hdisj1 : (({0, s, t} : Finset (ZMod (p ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j := by
    have h0s : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p s := fun h ↦ by
      have h1 := (ZMod.mem_cyclotomicCoset_comm hcop).mp h
      rw [hcoset0, Finset.mem_singleton] at h1; exact hs0 h1
    have h0t : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p t := fun h ↦ by
      have h1 := (ZMod.mem_cyclotomicCoset_comm hcop).mp h
      rw [hcoset0, Finset.mem_singleton] at h1; exact ht0 h1
    have hst : s ∉ cyclotomicCoset (p ^ m - 1) p t := fun h ↦
      hts ((ZMod.mem_cyclotomicCoset_comm hcop).mp h)
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact h0s | exact h0t | exact hst | exact hts |
      rwa [hcoset0, Finset.mem_singleton]
  have hdisj2 : (({0, 1, t * s⁻¹} : Finset (ZMod (p ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j := by
    have h01 : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p 1 := fun h ↦ by
      have h1 := (ZMod.mem_cyclotomicCoset_comm hcop).mp h
      rw [hcoset0, Finset.mem_singleton] at h1; exact h10 h1
    have h0t : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p (t * s⁻¹) := fun h ↦ by
      have h1 := (ZMod.mem_cyclotomicCoset_comm hcop).mp h
      rw [hcoset0, Finset.mem_singleton] at h1; exact ht_inv0 h1
    have h1t : (1 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p (t * s⁻¹) := fun h ↦
      ht_inv_not1 ((ZMod.mem_cyclotomicCoset_comm hcop).mp h)
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact h01 | exact h0t | exact h1t |
      exact ht_inv_not1 | rwa [hcoset0, Finset.mem_singleton]
  exact ⟨hs_inv, cyclicCode_equiv_mul_unit hp hm hβ hs_unit hdisj1 hdisj2⟩

end Class3

end Papers.arxiv_2509_09951
