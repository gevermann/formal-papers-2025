module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic

import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Prime-Power Modular Arithmetic and Binomial Sum Identities

Number-theoretic and binomial-sum lemmas for classifying endomorphisms `A` of a cyclic `p`-group
`ℤ / p^r ℤ` with `A^(p^η) = 1` and evaluating norm sums `N(A) = ∑_{j<p^η} A^j` in `ZMod (p ^ r)`.

## Main declarations

- `pow_prime_pow_modEq_one_iff_odd`, `pow_prime_pow_eq_one_iff_odd_zmod`: odd-prime solutions of
  `a ^ (p ^ η) = 1` modulo `p ^ r`.
- `pow_two_pow_modEq_one_iff_le_two`, `pow_two_pow_eq_one_iff_le_two_zmod`: `p = 2`, `1 ≤ r ≤ 2`.
- `pow_two_pow_modEq_one_iff_gt_two`, `sq_modEq_one_two_pow_iff`,
  `pow_two_pow_eq_one_iff_gt_two_zmod`: `p = 2`, `r > 2` and square roots of unity modulo `2 ^ m`.
- `sum_geom_one_add`, `prime_pow_dvd_choose_prime_pow`, `sum_geom_one_add_mul_prime_eq_zero`,
  `sum_geom_one_add_prime_pow_odd`, `sum_geom_one_add_four_mul_two`, `sum_geom_one_add_two_pow_gt`:
  hockey-stick sum, prime-power binomial divisibility, and positive-branch norm-sum evaluations.
- `altBinomSum` (`altBinomSum_def`, `altBinomSum_zero_left`, `altBinomSum_eq_zero_of_le`,
  `altBinomSum_succ_left`, `sum_geom_neg_one_sub`, `two_mul_altBinomSum_succ`,
  `altBinomSum_two_pow_zero`, `altBinomSum_two_pow_one`, `two_mul_altBinomSum_two_pow_succ`,
  `two_pow_dvd_four_pow_mul_altBinomSum_two_pow`, `two_pow_dvd_altBinomSum_two_pow`),
  `sum_geom_neg_one_sub_four_mul_eq_zero`, `sum_geom_neg_one_sub_two_pow_gt`: alternating binomial
  sums and negative-branch norm-sum evaluations.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`, Section 4:
- `\label{para ejemplos}`: `pow_prime_pow_modEq_one_iff_odd`, `pow_prime_pow_eq_one_iff_odd_zmod`.
- `\label{complemento para ejemplos}`: `pow_two_pow_modEq_one_iff_le_two`,
  `pow_two_pow_eq_one_iff_le_two_zmod`.
- `\label{para ejemploscon2}`: `pow_two_pow_modEq_one_iff_gt_two`.
- `\label{A para ejemploscon2}`: `sq_modEq_one_two_pow_iff`, `pow_two_pow_eq_one_iff_gt_two_zmod`.
- Equation `[4.14]`:
  `two_pow_dvd_four_pow_mul_altBinomSum_two_pow`, `two_pow_dvd_altBinomSum_two_pow`.
- Norm-sum evaluations in Section 4: `sum_geom_one_add`,
  `prime_pow_dvd_choose_prime_pow`, `sum_geom_one_add_mul_prime_eq_zero`,
  `sum_geom_one_add_prime_pow_odd`, `sum_geom_one_add_four_mul_two`, `sum_geom_one_add_two_pow_gt`,
  `sum_geom_neg_one_sub`, `sum_geom_neg_one_sub_four_mul_eq_zero`,
  `sum_geom_neg_one_sub_two_pow_gt`.

## Formalization Notes

- `\mathds{N}` in the source denotes positive integers `{1, 2, ...}`; `1 ≤ η` is genuinely needed
  in `\label{para ejemploscon2}`, whereas `\label{para ejemplos}` and
  `\label{complemento para ejemplos}` hold for all `η : ℕ`.
- In the source proof of the `r > η + 1` case (line 1893), the lower-bound chain for the 2-adic
  exponent `w` prints `\le` instead of `\ge` three times; the bound `w ≥ r` is valid.
-/

@[expose] public section

namespace Papers.arxiv_2506_12341

section PrimePowModEq

private lemma modEq_one_iff_int_dvd {a m : ℕ} :
    a ≡ 1 [MOD m] ↔ (m : ℤ) ∣ (a : ℤ) - 1 := by
  rw [← Int.natCast_modEq_iff, Int.modEq_comm, Int.modEq_iff_dvd, Nat.cast_one]

private lemma zmod_pow_eq_one_iff {n e : ℕ} [NeZero n] (a : ZMod n) :
    a ^ e = 1 ↔ a.val ^ e ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one]

private lemma pow_prime_pow_dvd_sub_one_iff {p d m r : ℕ} {b : ℤ}
    (hp : p.Prime) (hd : 1 ≤ d) (hpd : d + 2 ≤ p * d) (hdm : m + d ≤ r)
    (hb : (p : ℤ) ^ d ∣ b - 1) :
    (p : ℤ) ^ r ∣ b ^ (p ^ m) - 1 ↔ (p : ℤ) ^ (r - m) ∣ b - 1 := by
  have hstep : ∀ k : ℕ, d ≤ k →
      (p : ℤ) ∣ (p : ℤ) ^ k ∧ (p : ℤ) * (p : ℤ) ^ k * (p : ℤ) ∣ ((p : ℤ) ^ k) ^ p := fun k hk ↦ by
    have hp2 : 2 ≤ p := hp.two_le
    refine ⟨dvd_pow_self _ (by omega), ?_⟩
    rw [show (p : ℤ) * (p : ℤ) ^ k * (p : ℤ) = (p : ℤ) ^ (k + 2) by rw [pow_add, pow_two]; ring,
      ← pow_mul, mul_comm]
    exact pow_dvd_pow (p : ℤ) (by nlinarith)
  constructor
  · intro hbr; by_contra hnot
    have hbne : b - 1 ≠ 0 := fun h0 ↦ hnot (h0 ▸ dvd_zero _)
    set k := (b - 1).natAbs.factorization p
    have hnat : ∀ e : ℕ, (p : ℤ) ^ e ∣ b - 1 ↔ e ≤ k := fun e ↦ by
      rw [← Nat.cast_pow, Int.natCast_dvd,
        hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hbne)]
    have hklt : k < r - m := by contrapose! hnot; exact (hnat _).mpr hnot
    obtain ⟨c, hc⟩ := (hnat k).mpr le_rfl
    have hpc : ¬ (p : ℤ) ∣ c := fun ⟨q, hq⟩ ↦ by
      have := (hnat (k + 1)).mp ⟨q, by rw [hc, hq, pow_succ]; ring⟩; omega
    obtain ⟨hvu, hpuv⟩ := hstep k ((hnat d).mp hb)
    obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq hp hvu hpuv c m
    have hmk1 : (p : ℤ) ^ (m + k) * (p : ℤ) ∣ (p : ℤ) ^ (m + k) * (c + (p : ℤ) * y) := by
      rw [← pow_succ, show (p : ℤ) ^ (m + k) * (c + (p : ℤ) * y) = b ^ (p ^ m) - 1 by
        rw [show b = 1 + (p : ℤ) ^ k * c by linarith, hy, pow_add]; ring]
      exact (pow_dvd_pow (p : ℤ) (by omega : m + k + 1 ≤ r)).trans hbr
    exact hpc ((Int.dvd_add_left (dvd_mul_right (p : ℤ) y)).mp
      ((Int.mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mp hmk1))
  · rintro ⟨x, hx⟩
    obtain ⟨hvu, hpuv⟩ := hstep (r - m) (by omega)
    obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq hp hvu hpuv x m
    refine ⟨x + (p : ℤ) * y, ?_⟩
    rw [show b = 1 + (p : ℤ) ^ (r - m) * x by linarith, hy, add_sub_cancel_left, ← pow_add,
      show m + (r - m) = r by omega]

private lemma pow_prime_pow_modEq_one_iff_of_dvd {p d m r b : ℕ}
    (hp : p.Prime) (hd : 1 ≤ d) (hpd : d + 2 ≤ p * d) (hdm : m + d ≤ r)
    (hb : b ≡ 1 [MOD p ^ d]) :
    b ^ (p ^ m) ≡ 1 [MOD p ^ r] ↔ b ≡ 1 [MOD p ^ (r - m)] := by
  rw [modEq_one_iff_int_dvd, modEq_one_iff_int_dvd]; push_cast
  exact pow_prime_pow_dvd_sub_one_iff hp hd hpd hdm
    (by simpa [Nat.cast_pow] using modEq_one_iff_int_dvd.mp hb)

private lemma modEq_one_of_pow_prime_pow_modEq_one {p r η a : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (h : a ^ (p ^ η) ≡ 1 [MOD p ^ r]) : a ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((a ^ (p ^ η) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr (h.of_dvd (dvd_pow_self p (by omega)))
  rw [Nat.cast_pow, ZMod.pow_card_pow] at hz
  exact (ZMod.natCast_eq_natCast_iff a 1 p).mp hz

private lemma zmod_val_modEq_one_iff {p r m : ℕ} (hp : 1 < p) (hm : m ≤ r) (a : ZMod (p ^ r)) :
    a.val ≡ 1 [MOD p ^ m] ↔ ∃ k < p ^ (r - m), a = (1 + p ^ m * k : ℕ) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (by omega)⟩
  constructor
  · intro h
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨(a - 1).val, by simpa using ZMod.val_lt (a - 1), by simp⟩
    · have hmod : a.val % p ^ m = 1 := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (one_lt_pow₀ hp hm0)] using h
      refine ⟨a.val / p ^ m, Nat.div_lt_of_lt_mul ?_, ?_⟩
      · rw [← pow_add, Nat.add_sub_of_le hm]; exact ZMod.val_lt a
      · rw [show 1 + p ^ m * (a.val / p ^ m) = a.val by
          have := Nat.div_add_mod a.val (p ^ m); omega, ZMod.natCast_zmod_val]
  · rintro ⟨k, -, rfl⟩
    have hmod_r : ((1 + p ^ m * k : ℕ) : ZMod (p ^ r)).val ≡ 1 + p ^ m * k [MOD p ^ r] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _)
    exact (hmod_r.of_dvd (pow_dvd_pow p hm)).trans (by simp [Nat.ModEq])

private lemma pow_modEq_one_of_min {p r η η₀ a : ℕ} (hle : η₀ ≤ η)
    (h : a ^ (p ^ η₀) ≡ 1 [MOD p ^ r]) : a ^ (p ^ η) ≡ 1 [MOD p ^ r] := by
  rw [show p ^ η = p ^ η₀ * p ^ (η - η₀) by rw [← pow_add, Nat.add_sub_of_le hle], pow_mul]
  simpa [one_pow] using h.pow (p ^ (η - η₀))

/-- For an odd prime `p`, `1 ≤ r`, and `η a : ℕ`, with `η₀ = min (r - 1) η`:
`a ^ (p ^ η) ≡ 1 [MOD p ^ r] ↔ a ^ (p ^ η₀) ≡ 1 [MOD p ^ r]` and
`a ^ (p ^ η₀) ≡ 1 [MOD p ^ r] ↔ a ≡ 1 [MOD p ^ (r - η₀)]`. -/
theorem pow_prime_pow_modEq_one_iff_odd {p r η a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : 1 ≤ r) :
    (a ^ (p ^ η) ≡ 1 [MOD p ^ r] ↔ a ^ (p ^ min (r - 1) η) ≡ 1 [MOD p ^ r]) ∧
      (a ^ (p ^ min (r - 1) η) ≡ 1 [MOD p ^ r] ↔ a ≡ 1 [MOD p ^ (r - min (r - 1) η)]) := by
  set η₀ := min (r - 1) η
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpart2 : a ^ (p ^ η₀) ≡ 1 [MOD p ^ r] ↔ a ≡ 1 [MOD p ^ (r - η₀)] :=
    ⟨fun h ↦ (pow_prime_pow_modEq_one_iff_of_dvd hp le_rfl (by omega) (by omega)
        (by simpa using modEq_one_of_pow_prime_pow_modEq_one hp hr h)).mp h,
      fun h ↦ (pow_prime_pow_modEq_one_iff_of_dvd hp le_rfl (by omega) (by omega)
        (by simpa using h.of_dvd (dvd_pow_self p (by omega)))).mpr h⟩
  refine ⟨⟨fun h ↦ ?_, pow_modEq_one_of_min (min_le_right _ _)⟩, hpart2⟩
  by_cases hle : η ≤ r - 1
  · simpa [show η₀ = η from min_eq_right hle] using h
  · exact hpart2.mpr (by simpa [show η₀ = r - 1 from min_eq_left (by omega),
      show r - (r - 1) = 1 by omega] using modEq_one_of_pow_prime_pow_modEq_one hp hr h)

/-- For an odd prime `p`, `1 ≤ r`, and `η : ℕ`, `a ^ (p ^ η) = 1` in `ZMod (p ^ r)` iff
`a = 1 + p ^ (r - η₀) * k` for some `k < p ^ η₀`, where `η₀ = min (r - 1) η`. -/
theorem pow_prime_pow_eq_one_iff_odd_zmod {p r η : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : 1 ≤ r) (a : ZMod (p ^ r)) :
    a ^ (p ^ η) = 1 ↔
      ∃ k < p ^ min (r - 1) η, a = (1 + p ^ (r - min (r - 1) η) * k : ℕ) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  set η₀ := min (r - 1) η
  have h2 := pow_prime_pow_modEq_one_iff_odd (a := a.val) hp hp2 hr (η := η)
  rw [zmod_pow_eq_one_iff, h2.1, h2.2, zmod_val_modEq_one_iff hp.one_lt (Nat.sub_le r η₀) a,
    show r - (r - η₀) = η₀ by omega]

/-- For `p = 2`, `1 ≤ r ≤ 2`, and `η a : ℕ`, with `η₀ = min (r - 1) η`:
`a ^ (2 ^ η) ≡ 1 [MOD 2 ^ r] ↔ a ^ (2 ^ η₀) ≡ 1 [MOD 2 ^ r]` and
`a ^ (2 ^ η₀) ≡ 1 [MOD 2 ^ r] ↔ a ≡ 1 [MOD 2 ^ (r - η₀)]`. -/
theorem pow_two_pow_modEq_one_iff_le_two {r η a : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    (a ^ (2 ^ η) ≡ 1 [MOD 2 ^ r] ↔ a ^ (2 ^ min (r - 1) η) ≡ 1 [MOD 2 ^ r]) ∧
      (a ^ (2 ^ min (r - 1) η) ≡ 1 [MOD 2 ^ r] ↔ a ≡ 1 [MOD 2 ^ (r - min (r - 1) η)]) := by
  interval_cases r
  · simp only [Nat.sub_self, zero_min, pow_zero, pow_one, Nat.sub_zero, iff_self, and_true]
    exact ⟨modEq_one_of_pow_prime_pow_modEq_one Nat.prime_two le_rfl,
      fun h ↦ by simpa [one_pow] using h.pow (2 ^ η)⟩
  · rcases eq_or_ne η 0 with rfl | hη
    · simp
    · simp only [show min (2 - 1) η = 1 by omega, pow_one, show 2 - 1 = 1 by rfl]
      have hsq : a ^ 2 ≡ 1 [MOD 4] ↔ a ≡ 1 [MOD 2] := by
        change a ^ 2 % 4 = 1 ↔ a % 2 = 1
        rw [Nat.pow_mod, show a % 2 = (a % 4) % 2 by omega]
        have hlt : a % 4 < 4 := Nat.mod_lt a (by norm_num)
        interval_cases (a % 4) <;> decide
      exact ⟨⟨fun h ↦ hsq.mpr (modEq_one_of_pow_prime_pow_modEq_one Nat.prime_two
          (by norm_num) h), fun h ↦ by
        simpa using pow_modEq_one_of_min (p := 2) (r := 2) (η := η) (η₀ := 1)
          (by omega) (by simpa using h)⟩, hsq⟩

/-- For `p = 2`, `1 ≤ r ≤ 2`, and `η : ℕ`, `a ^ (2 ^ η) = 1` in `ZMod (2 ^ r)` iff
`a = 1 + 2 ^ (r - η₀) * k` for some `k < 2 ^ η₀`, where `η₀ = min (r - 1) η`. -/
theorem pow_two_pow_eq_one_iff_le_two_zmod {r η : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (a : ZMod (2 ^ r)) :
    a ^ (2 ^ η) = 1 ↔
      ∃ k < 2 ^ min (r - 1) η, a = (1 + 2 ^ (r - min (r - 1) η) * k : ℕ) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r two_ne_zero⟩
  set η₀ := min (r - 1) η
  have h2 := pow_two_pow_modEq_one_iff_le_two (a := a.val) hr1 hr2 (η := η)
  rw [zmod_pow_eq_one_iff, h2.1, h2.2, zmod_val_modEq_one_iff (by norm_num) (Nat.sub_le r η₀) a,
    show r - (r - η₀) = η₀ by omega]

/-- For `r > 2`, `1 ≤ η`, and `a : ℕ`, with `η₀ = min (r - 2) η`:
`a ^ (2 ^ η) ≡ 1 [MOD 2 ^ r] ↔ a ^ (2 ^ η₀) ≡ 1 [MOD 2 ^ r]` and
`a ^ (2 ^ η₀) ≡ 1 [MOD 2 ^ r] ↔ a ^ 2 ≡ 1 [MOD 2 ^ (r + 1 - η₀)]`. -/
theorem pow_two_pow_modEq_one_iff_gt_two {r η a : ℕ} (hr : 2 < r) (hη : 1 ≤ η) :
    (a ^ (2 ^ η) ≡ 1 [MOD 2 ^ r] ↔ a ^ (2 ^ min (r - 2) η) ≡ 1 [MOD 2 ^ r]) ∧
      (a ^ (2 ^ min (r - 2) η) ≡ 1 [MOD 2 ^ r] ↔ a ^ 2 ≡ 1 [MOD 2 ^ (r + 1 - min (r - 2) η)]) := by
  set η₀ := min (r - 2) η
  have hpow_nat : (a ^ 2) ^ (2 ^ (η₀ - 1)) = a ^ (2 ^ η₀) := by
    rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ η₀)]
  have hodd_sq : ∀ x : ℕ, x ≡ 1 [MOD 2] → x ^ 2 ≡ 1 [MOD 2 ^ 3] := fun x hx ↦ by
    have hmod : x % 2 = 1 := by simpa [Nat.ModEq] using hx
    rw [modEq_one_iff_int_dvd]; push_cast
    rcases Nat.even_or_odd (x / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (2 * k + 1), by rw [show (x : ℤ) = 4 * k + 1 by omega]; ring⟩
    · exact ⟨(k + 1) * (2 * k + 1), by rw [show (x : ℤ) = 4 * k + 3 by omega]; ring⟩
  have hpart2 : a ^ (2 ^ η₀) ≡ 1 [MOD 2 ^ r] ↔ a ^ 2 ≡ 1 [MOD 2 ^ (r + 1 - η₀)] := by
    rw [← hpow_nat, show r + 1 - η₀ = r - (η₀ - 1) by omega]
    exact ⟨fun h ↦ (pow_prime_pow_modEq_one_iff_of_dvd (d := 2) Nat.prime_two (by norm_num)
        (by norm_num) (by omega) ((hodd_sq a (modEq_one_of_pow_prime_pow_modEq_one Nat.prime_two
          (by omega) (hpow_nat ▸ h))).of_dvd (pow_dvd_pow 2 (by norm_num : 2 ≤ 3)))).mp h,
      fun h ↦ (pow_prime_pow_modEq_one_iff_of_dvd (d := 2) Nat.prime_two (by norm_num)
        (by norm_num) (by omega) (h.of_dvd (pow_dvd_pow 2 (by omega)))).mpr h⟩
  refine ⟨⟨fun h ↦ ?_, pow_modEq_one_of_min (min_le_right _ _)⟩, hpart2⟩
  by_cases hle : η ≤ r - 2
  · simpa [show η₀ = η from min_eq_right hle] using h
  · exact hpart2.mpr (by simpa [show η₀ = r - 2 from min_eq_left (by omega),
      show r + 1 - (r - 2) = 3 by omega] using
        (hodd_sq a (modEq_one_of_pow_prime_pow_modEq_one Nat.prime_two (by omega) h)))

/-- For `2 ≤ m` and `a : ℤ`, `a ^ 2 ≡ 1 [ZMOD 2 ^ m]` iff
`a ≡ 1 [ZMOD 2 ^ (m - 1)]` or `a ≡ -1 [ZMOD 2 ^ (m - 1)]`. -/
theorem sq_modEq_one_two_pow_iff {m : ℕ} (hm : 2 ≤ m) (a : ℤ) :
    a ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ m] ↔
      a ≡ 1 [ZMOD (2 : ℤ) ^ (m - 1)] ∨ a ≡ -1 [ZMOD (2 : ℤ) ^ (m - 1)] := by
  have hpow : (2 : ℤ) ^ m = (2 : ℤ) ^ (m - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  constructor
  · intro h
    have hdvd : (2 : ℤ) ^ m ∣ (a - 1) * (a + 1) := by
      simpa [show (a - 1) * (a + 1) = -(1 - a ^ 2) by ring] using (Int.modEq_iff_dvd.mp h).neg_right
    obtain ⟨u, hu⟩ : (2 : ℤ) ∣ a - 1 :=
      (Int.prime_two.dvd_or_dvd ((dvd_pow_self (2 : ℤ) (by omega)).trans hdvd)).elim id
        (fun h2 ↦ by simpa [show a - 1 = (a + 1) - 2 by ring] using dvd_sub h2 dvd_rfl)
    have hadd_eq : a + 1 = 2 * (u + 1) := by linarith
    have hprod : (2 : ℤ) ^ (m - 2) ∣ u * (u + 1) := by
      rw [show (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) by
        rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hm],
        hu, hadd_eq] at hdvd
      exact (Int.mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp
        (by simpa [show 2 * u * (2 * (u + 1)) = 4 * (u * (u + 1)) by ring] using hdvd)
    have hlift : ∀ v w : ℤ, (2 : ℤ) ^ (m - 2) ∣ v * w → ¬ (2 : ℤ) ∣ w →
        (2 : ℤ) ^ (m - 1) ∣ 2 * v := fun v w hvw hw ↦ by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
      exact mul_dvd_mul_left 2
        ((Int.prime_two.coprime_iff_not_dvd.mpr hw).pow_left.dvd_of_dvd_mul_right hvw)
    rcases Int.even_or_odd u with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl (Int.modEq_iff_dvd.mpr (hu ▸ hlift u (u + 1) hprod (by omega))).symm
    · exact Or.inr (Int.modEq_iff_dvd.mpr (by
        rw [show -1 - a = -(2 * (u + 1)) by linarith]
        exact (hlift (u + 1) u (mul_comm u _ ▸ hprod) (by omega)).neg_right))
  · have hdir : ∀ s : ℤ, s ^ 2 = 1 →
        a ≡ s [ZMOD (2 : ℤ) ^ (m - 1)] → a ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ m] := fun s hs hmod ↦ by
      have hd1 : (2 : ℤ) ^ (m - 1) ∣ a - s := Int.modEq_iff_dvd.mp hmod.symm
      have h2 : (2 : ℤ) ∣ a + s := by
        simpa [show a + s = (a - s) + 2 * s by ring] using
          dvd_add ((dvd_pow_self (2 : ℤ) (by omega)).trans hd1) (dvd_mul_right 2 s)
      exact (Int.modEq_iff_dvd.mpr (by
        rw [show a ^ 2 - 1 = (a - s) * (a + s) by linear_combination hs]
        exact hpow ▸ mul_dvd_mul hd1 h2)).symm
    exact fun h ↦ h.elim (hdir 1 (by norm_num)) (hdir (-1) (by norm_num))

/-- For `r > 2` and `1 ≤ η`, `a ^ (2 ^ η) = 1` in `ZMod (2 ^ r)` iff
`a = ±(1 + 2 ^ (r - η₀) * k)` for some `k < 2 ^ η₀`, where `η₀ = min (r - 2) η`. -/
theorem pow_two_pow_eq_one_iff_gt_two_zmod {r η : ℕ} (hr : 2 < r) (hη : 1 ≤ η)
    (a : ZMod (2 ^ r)) :
    a ^ (2 ^ η) = 1 ↔
      ∃ (s : Bool) (k : ℕ), k < 2 ^ min (r - 2) η ∧
        a = if s then ((1 + 2 ^ (r - min (r - 2) η) * k : ℕ) : ZMod (2 ^ r))
          else -((1 + 2 ^ (r - min (r - 2) η) * k : ℕ) : ZMod (2 ^ r)) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r two_ne_zero⟩
  set η₀ := min (r - 2) η
  have hle : r - η₀ ≤ r := Nat.sub_le r η₀
  have h2 := pow_two_pow_modEq_one_iff_gt_two (a := a.val) hr hη
  have hneg : ((a.val : ℤ) ≡ -1 [ZMOD (2 : ℤ) ^ (r - η₀)]) ↔ (-a).val ≡ 1 [MOD 2 ^ (r - η₀)] := by
    have hdvd : (2 : ℤ) ^ (r - η₀) ∣ ((-a).val : ℤ) + a.val := by
      exact_mod_cast (pow_dvd_pow 2 hle).trans ((ZMod.natCast_eq_zero_iff _ _).mp (by simp))
    have hmod_neg : ((-a).val : ℤ) ≡ -(a.val : ℤ) [ZMOD (2 : ℤ) ^ (r - η₀)] := by
      rw [Int.modEq_iff_dvd, show -(a.val : ℤ) - ((-a).val : ℤ) = -(((-a).val : ℤ) + a.val) by ring]
      exact hdvd.neg_right
    rw [← Int.natCast_modEq_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact ⟨fun h ↦ hmod_neg.trans (by simpa using h.neg),
      fun h ↦ by simpa using (hmod_neg.symm.trans h).neg⟩
  rw [zmod_pow_eq_one_iff, h2.1, h2.2, ← Int.natCast_modEq_iff]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [sq_modEq_one_two_pow_iff (by omega : 2 ≤ r + 1 - η₀) (a.val : ℤ),
    show r + 1 - η₀ - 1 = r - η₀ by omega, hneg,
    show ((a.val : ℤ) ≡ 1 [ZMOD (2 : ℤ) ^ (r - η₀)]) ↔ a.val ≡ 1 [MOD 2 ^ (r - η₀)] by
      simpa using (Int.natCast_modEq_iff (a := a.val) (b := 1) (n := 2 ^ (r - η₀))),
    zmod_val_modEq_one_iff (by norm_num) hle a, zmod_val_modEq_one_iff (by norm_num) hle (-a),
    show r - (r - η₀) = η₀ by omega]
  exact ⟨fun h ↦ h.elim (fun ⟨k, hk, hEq⟩ ↦ ⟨true, k, hk, by simpa using hEq⟩)
      (fun ⟨k, hk, hEq⟩ ↦ ⟨false, k, hk, by simp [← hEq]⟩),
    fun ⟨s, k, hk, hEq⟩ ↦ by
      cases s
      · exact Or.inr ⟨k, hk, by simp [hEq]⟩
      · exact Or.inl ⟨k, hk, by simpa using hEq⟩⟩

end PrimePowModEq

section GeomBinomSums

/-- Hockey-stick expansion of `∑_{j=0}^{h-1} (1 + x)^j` in any commutative semiring. -/
theorem sum_geom_one_add {R : Type*} [CommSemiring R] (x : R) (h : ℕ) :
    ∑ j ∈ Finset.range h, (1 + x) ^ j =
      ∑ ℓ ∈ Finset.range h, (h.choose (ℓ + 1) : R) * x ^ ℓ := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, add_comm 1 x, add_pow, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
    rw [← add_assoc, ← Finset.sum_add_distrib, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [Nat.choose_succ_succ', Nat.cast_add]; ring
    · simp

/-- For prime `p`, `ℓ < p ^ η`, and `ℓ + 1 = p ^ t * v` with `¬ p ∣ v`, we have
`p ^ (η - t) ∣ (p ^ η).choose (ℓ + 1)`. -/
theorem prime_pow_dvd_choose_prime_pow {p η ℓ t v : ℕ} (hp : p.Prime)
    (hℓ : ℓ < p ^ η) (hfac : ℓ + 1 = p ^ t * v) (hv : ¬ p ∣ v) :
    p ^ (η - t) ∣ (p ^ η).choose (ℓ + 1) := by
  have hv0 : v ≠ 0 := by intro h0; simp [h0] at hfac
  have hft : (ℓ + 1).factorization p = t := by
    rw [hfac, Nat.factorization_mul (pow_ne_zero t hp.ne_zero) hv0, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hv,
      add_zero]
  rw [← hft, ← Nat.factorization_choose_prime_pow hp (Nat.succ_le_of_lt hℓ) (Nat.succ_ne_zero ℓ)]
  exact Nat.ordProj_dvd _ p

private lemma factorization_choose_dvd_and_bounds {p η ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ < p ^ η) :
    p ^ (η - (ℓ + 1).factorization p) ∣ (p ^ η).choose (ℓ + 1) ∧
      (ℓ + 1).factorization p ≤ η ∧ (ℓ + 1).factorization p ≤ ℓ := by
  set t := (ℓ + 1).factorization p
  have hdvd : p ^ (η - t) ∣ (p ^ η).choose (ℓ + 1) := by
    rw [← Nat.factorization_choose_prime_pow hp (Nat.succ_le_of_lt hℓ) (Nat.succ_ne_zero ℓ)]
    exact Nat.ordProj_dvd _ p
  have hpt_le : p ^ t ≤ ℓ + 1 := Nat.le_of_dvd (Nat.succ_pos ℓ) (Nat.ordProj_dvd (ℓ + 1) p)
  have ht_le_η : t ≤ η := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hpt_le.trans hℓ)
  have ht_le_ℓ : t ≤ ℓ := by
    have := Nat.pow_le_pow_left hp.two_le t; have : t < 2 ^ t := Nat.lt_two_pow_self; omega
  exact ⟨hdvd, ht_le_η, ht_le_ℓ⟩

private lemma add_two_le_two_pow {t : ℕ} (ht : 2 ≤ t) : t + 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ']; omega

private lemma exp_ge_of_lt_sub_one {r η u ℓ t : ℕ} (hηr : η < r) (ht : t ≤ η) (hℓ : 1 ≤ ℓ)
    (htℓ : t ≤ ℓ - 1) : r ≤ η - t + (r - η + u) * ℓ := by
  have : (r - η + u) * ℓ = (r - η + u) + (r - η + u) * (ℓ - 1) := by
    rw [← mul_one_add, Nat.add_sub_of_le hℓ]
  have : 1 * (ℓ - 1) ≤ (r - η + u) * (ℓ - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma choose_two_pow_two {η : ℕ} (hη : 1 ≤ η) :
    (2 ^ η).choose 2 = 2 ^ (η - 1) * (2 ^ η - 1) := by
  rw [Nat.choose_two_right]
  nth_rw 1 [show 2 ^ η = 2 * 2 ^ (η - 1) by rw [← pow_succ', Nat.sub_add_cancel hη]]
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma zmod_choose_mul_pow_eq_zero {p r η e ℓ s : ℕ} (hp : p.Prime) (hℓ : ℓ < p ^ η)
    (hexp : r ≤ η - (ℓ + 1).factorization p + e * ℓ) :
    ((p ^ η).choose (ℓ + 1) : ZMod (p ^ r)) * ((p ^ e * s : ℕ) : ZMod (p ^ r)) ^ ℓ = 0 := by
  obtain ⟨hdvd, -, -⟩ := factorization_choose_dvd_and_bounds hp hℓ
  have hzero : (((p ^ η).choose (ℓ + 1) * (p ^ e) ^ ℓ : ℕ) : ZMod (p ^ r)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((pow_dvd_pow p hexp).trans
      (by rw [pow_add, ← pow_mul]; exact mul_dvd_mul hdvd dvd_rfl))
  rw [show ((p ^ η).choose (ℓ + 1) : ZMod (p ^ r)) * ((p ^ e * s : ℕ) : ZMod (p ^ r)) ^ ℓ =
      (((p ^ η).choose (ℓ + 1) * (p ^ e) ^ ℓ : ℕ) : ZMod (p ^ r)) * (s : ZMod (p ^ r)) ^ ℓ by
    push_cast; ring, hzero, zero_mul]

/-- For prime `p`, `r ≤ η`, and `k : ℕ`,
`∑_{j=0}^{p^η - 1} (1 + p * k)^j = 0` in `ZMod (p ^ r)`. -/
theorem sum_geom_one_add_mul_prime_eq_zero {p r η : ℕ} (hp : p.Prime) (hrη : r ≤ η) (k : ℕ) :
    ∑ j ∈ Finset.range (p ^ η), (1 + p * k : ZMod (p ^ r)) ^ j = 0 := by
  rw [sum_geom_one_add]
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  obtain ⟨-, ht_le_η, ht_le_ℓ⟩ := factorization_choose_dvd_and_bounds hp (Finset.mem_range.mp hℓ)
  simpa [pow_one, Nat.cast_mul] using
    zmod_choose_mul_pow_eq_zero (r := r) (e := 1) (s := k) hp (Finset.mem_range.mp hℓ) (by omega)

/-- For an odd prime `p`, `η < r`, and `u s : ℕ`,
`∑_{j=0}^{p^η - 1} (1 + p^(r - η + u) * s)^j = p ^ η` in `ZMod (p ^ r)`. -/
theorem sum_geom_one_add_prime_pow_odd {p r η u s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hηr : η < r) :
    ∑ j ∈ Finset.range (p ^ η), (1 + (p ^ (r - η + u) * s : ℕ) : ZMod (p ^ r)) ^ j =
      (p ^ η : ZMod (p ^ r)) := by
  rw [sum_geom_one_add, Finset.sum_eq_single 0]
  · simp
  · intro ℓ hℓ hℓ0
    have hℓ' : ℓ < p ^ η := Finset.mem_range.mp hℓ
    obtain ⟨-, ht_le_η, -⟩ := factorization_choose_dvd_and_bounds hp hℓ'
    set t := (ℓ + 1).factorization p
    have hpt_le : p ^ t ≤ ℓ + 1 := Nat.le_of_dvd (Nat.succ_pos ℓ) (Nat.ordProj_dvd (ℓ + 1) p)
    have ht_lt_ℓ : t ≤ ℓ - 1 := by
      rcases lt_or_ge t 2 with ht2 | ht2
      · interval_cases t
        · omega
        · have : 3 ≤ p := by have := hp.two_le; omega
          rw [pow_one] at hpt_le; omega
      · have := add_two_le_two_pow ht2; have := Nat.pow_le_pow_left hp.two_le t; omega
    exact zmod_choose_mul_pow_eq_zero (r := r) (e := r - η + u) (s := s) hp hℓ'
      (exp_ge_of_lt_sub_one hηr ht_le_η (by omega) ht_lt_ℓ)
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (pow_pos hp.pos η)) h0

/-- For `r ≤ η + 1` and `k : ℕ`, `∑_{j=0}^{2^η - 1} (1 + 4 * k)^j = 2 ^ η` in `ZMod (2 ^ r)`. -/
theorem sum_geom_one_add_four_mul_two {r η : ℕ} (hr : r ≤ η + 1) (k : ℕ) :
    ∑ j ∈ Finset.range (2 ^ η), (1 + 4 * (k : ZMod (2 ^ r))) ^ j = (2 ^ η : ZMod (2 ^ r)) := by
  rw [sum_geom_one_add, Finset.sum_eq_single 0]
  · simp
  · intro ℓ hℓ hℓ0
    have hℓ' : ℓ < 2 ^ η := Finset.mem_range.mp hℓ
    obtain ⟨-, ht_le_η, ht_le_ℓ⟩ := factorization_choose_dvd_and_bounds Nat.prime_two hℓ'
    simpa [show ((2 ^ 2 * k : ℕ) : ZMod (2 ^ r)) = 4 * (k : ZMod (2 ^ r)) by push_cast; norm_num]
      using zmod_choose_mul_pow_eq_zero (r := r) (e := 2) (s := k) Nat.prime_two hℓ' (by omega)
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (by positivity)) h0

/-- For `1 ≤ η`, `η < r`, and `u s : ℕ`,
`∑_{j=0}^{2^η - 1} (1 + 2^(r - η + u) * s)^j = 2^η * (1 - 2^(r + u - η - 1) * s)` in
`ZMod (2 ^ r)`. -/
theorem sum_geom_one_add_two_pow_gt {r η u s : ℕ} (hη : 1 ≤ η) (hηr : η < r) :
    ∑ j ∈ Finset.range (2 ^ η), (1 + (2 ^ (r - η + u) * s : ℕ) : ZMod (2 ^ r)) ^ j =
      (((2 ^ η : ℤ) * (1 - (2 : ℤ) ^ (r + u - η - 1) * s) : ℤ) : ZMod (2 ^ r)) := by
  rw [sum_geom_one_add, ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ 2 ^ η from
    (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) hη))]
  have hrest : ∑ ℓ ∈ Finset.Ico 2 (2 ^ η),
      ((2 ^ η).choose (ℓ + 1) : ZMod (2 ^ r)) *
        ((2 ^ (r - η + u) * s : ℕ) : ZMod (2 ^ r)) ^ ℓ = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Ico] at hℓ
    obtain ⟨-, ht_le_η, -⟩ := factorization_choose_dvd_and_bounds Nat.prime_two hℓ.2
    set t := (ℓ + 1).factorization 2
    have ht_lt_ℓ : t ≤ ℓ - 1 := by
      rcases lt_or_ge t 2 with ht2 | ht2
      · omega
      · have h2t : 2 ^ t ≤ ℓ + 1 := Nat.le_of_dvd (Nat.succ_pos ℓ) (Nat.ordProj_dvd (ℓ + 1) 2)
        have := add_two_le_two_pow ht2; omega
    exact zmod_choose_mul_pow_eq_zero (r := r) (e := r - η + u) (s := s) Nat.prime_two hℓ.2
      (exp_ge_of_lt_sub_one hηr ht_le_η (by omega) ht_lt_ℓ)
  rw [hrest, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_add, pow_zero, mul_one, pow_one, Nat.choose_one_right, choose_two_pow_two hη]
  have hterm_zero : (2 : ZMod (2 ^ r)) ^ (r + u + η - 1) = 0 := by
    simpa [Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff (2 ^ (r + u + η - 1)) (2 ^ r)).mpr (pow_dvd_pow 2 (by omega))
  push_cast
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have h1 : (2 : ZMod (2 ^ r)) ^ (η - 1) * (2 : ZMod (2 ^ r)) ^ (r - η + u) =
      (2 : ZMod (2 ^ r)) ^ (r + u - 1) := by
    rw [← pow_add, show (η - 1) + (r - η + u) = r + u - 1 by omega]
  have h2 : (2 : ZMod (2 ^ r)) ^ (r + u - 1) * (2 : ZMod (2 ^ r)) ^ η = 0 := by
    rw [← pow_add, show (r + u - 1) + η = r + u + η - 1 by omega, hterm_zero]
  have h3 : (2 : ZMod (2 ^ r)) ^ η * (2 : ZMod (2 ^ r)) ^ (r + u - η - 1) =
      (2 : ZMod (2 ^ r)) ^ (r + u - 1) := by
    rw [← pow_add, show η + (r + u - η - 1) = r + u - 1 by omega]
  linear_combination ((2 : ZMod (2 ^ r)) ^ η - 1) * s * h1 + s * h2 + s * h3

end GeomBinomSums

section AlternatingBinomSums

/-- The alternating binomial sum `A_{h, ℓ} = ∑_{j=ℓ}^{h-1} (-1)^j * C(j, ℓ)` in `ℤ`. -/
def altBinomSum (h ℓ : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ico ℓ h, (-1 : ℤ) ^ j * (j.choose ℓ : ℤ)

/-- Unfolding equation for `altBinomSum`. -/
theorem altBinomSum_def (h ℓ : ℕ) :
    altBinomSum h ℓ = ∑ j ∈ Finset.Ico ℓ h, (-1 : ℤ) ^ j * (j.choose ℓ : ℤ) := rfl

@[simp, grind =]
theorem altBinomSum_zero_left (ℓ : ℕ) : altBinomSum 0 ℓ = 0 := by simp [altBinomSum_def]

/-- `altBinomSum h ℓ` vanishes whenever `h ≤ ℓ`. -/
theorem altBinomSum_eq_zero_of_le {h ℓ : ℕ} (hℓ : h ≤ ℓ) : altBinomSum h ℓ = 0 := by
  simp [altBinomSum_def, Finset.Ico_eq_empty_of_le hℓ]

/-- Step recurrence in the upper limit `h` for `altBinomSum`. -/
theorem altBinomSum_succ_left (h ℓ : ℕ) :
    altBinomSum (h + 1) ℓ = altBinomSum h ℓ + (-1 : ℤ) ^ h * (h.choose ℓ : ℤ) := by
  rcases lt_or_ge h ℓ with hlt | hle
  · rw [altBinomSum_eq_zero_of_le hlt, altBinomSum_eq_zero_of_le hlt.le,
      Nat.choose_eq_zero_of_lt hlt]; simp
  · simp only [altBinomSum_def]; exact Finset.sum_Ico_succ_top hle _

/-- Expansion of `∑_{j=0}^{h-1} (-1 - x)^j` via `altBinomSum` in any commutative ring. -/
theorem sum_geom_neg_one_sub {R : Type*} [CommRing R] (x : R) (h : ℕ) :
    ∑ j ∈ Finset.range h, (-1 - x) ^ j = ∑ ℓ ∈ Finset.range h, (altBinomSum h ℓ : R) * x ^ ℓ := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, show (-1 - x) ^ h =
        ∑ ℓ ∈ Finset.range (h + 1), (((-1 : ℤ) ^ h * (h.choose ℓ : ℤ) : ℤ) : R) * x ^ ℓ by
      rw [show (-1 - x) ^ h = (-1 : R) ^ h * (x + 1) ^ h by rw [← mul_pow]; congr 1; ring,
        add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by push_cast; ring,
      Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [altBinomSum_succ_left, Int.cast_add]; ring
    · rw [altBinomSum_succ_left, altBinomSum_eq_zero_of_le le_rfl, zero_add]

/-- General recurrence `2 * A_{h, ℓ + 1} = -A_{h, ℓ} - (-1)^h * C(h, ℓ + 1)` for `altBinomSum`. -/
theorem two_mul_altBinomSum_succ (h ℓ : ℕ) :
    2 * altBinomSum h (ℓ + 1) = -altBinomSum h ℓ - (-1 : ℤ) ^ h * (h.choose (ℓ + 1) : ℤ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [altBinomSum_succ_left, altBinomSum_succ_left, mul_add, ih, Nat.choose_succ_succ',
      Nat.cast_add, pow_succ]; ring

/-- For `1 ≤ η`, `altBinomSum (2 ^ η) 0 = 0`. -/
theorem altBinomSum_two_pow_zero {η : ℕ} (hη : 1 ≤ η) : altBinomSum (2 ^ η) 0 = 0 := by
  suffices ∀ m : ℕ, altBinomSum (2 * m) 0 = 0 from
    (show 2 ^ η = 2 * 2 ^ (η - 1) by rw [← pow_succ', Nat.sub_add_cancel hη]) ▸ this _
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, altBinomSum_succ_left, altBinomSum_succ_left, ih]
    simp [pow_add, pow_mul]

/-- For `1 ≤ η`, `2 * altBinomSum (2 ^ η) (ℓ + 1) = -altBinomSum (2 ^ η) ℓ - C(2 ^ η, ℓ + 1)`. -/
theorem two_mul_altBinomSum_two_pow_succ {η : ℕ} (hη : 1 ≤ η) (ℓ : ℕ) :
    2 * altBinomSum (2 ^ η) (ℓ + 1) = -altBinomSum (2 ^ η) ℓ - ((2 ^ η).choose (ℓ + 1) : ℤ) := by
  rw [two_mul_altBinomSum_succ, (even_two.pow_of_ne_zero (by omega)).neg_one_pow, one_mul]

/-- For `1 ≤ η`, `altBinomSum (2 ^ η) 1 = -(2 : ℤ) ^ (η - 1)`. -/
theorem altBinomSum_two_pow_one {η : ℕ} (hη : 1 ≤ η) :
    altBinomSum (2 ^ η) 1 = -(2 : ℤ) ^ (η - 1) := by
  have hrec := two_mul_altBinomSum_two_pow_succ hη 0
  rw [altBinomSum_two_pow_zero hη, Nat.choose_one_right, neg_zero, zero_sub,
    show ((2 ^ η : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (η - 1) by
      push_cast; rw [← pow_succ', Nat.sub_add_cancel hη]] at hrec
  linarith

/-- For `1 ≤ η` and `2 ≤ ℓ`, `(2 : ℤ) ^ (η + 2) ∣ (4 : ℤ) ^ ℓ * altBinomSum (2 ^ η) ℓ`. -/
theorem two_pow_dvd_four_pow_mul_altBinomSum_two_pow {η ℓ : ℕ} (hη : 1 ≤ η) (hℓ : 2 ≤ ℓ) :
    (2 : ℤ) ^ (η + 2) ∣ (4 : ℤ) ^ ℓ * altBinomSum (2 ^ η) ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have hrec := two_mul_altBinomSum_two_pow_succ hη 1
    rw [altBinomSum_two_pow_one hη, choose_two_pow_two hη, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hrec
    refine ⟨2 * (1 - (2 : ℤ) ^ (η - 1)), ?_⟩
    rw [show (4 : ℤ) ^ 2 * altBinomSum (2 ^ η) 2 = 8 * (2 * altBinomSum (2 ^ η) 2) by ring,
      hrec, pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num,
      show (2 : ℤ) ^ η = 2 * (2 : ℤ) ^ (η - 1) by rw [← pow_succ', Nat.sub_add_cancel hη]]; ring
  | succ m hm ih =>
    rw [show (4 : ℤ) ^ (m + 1) * altBinomSum (2 ^ η) (m + 1) =
        -2 * ((4 : ℤ) ^ m * altBinomSum (2 ^ η) m) -
          2 * (4 : ℤ) ^ m * (((2 ^ η).choose (m + 1) : ℕ) : ℤ) by
      rw [show (4 : ℤ) ^ (m + 1) * altBinomSum (2 ^ η) (m + 1) =
          2 * (4 : ℤ) ^ m * (2 * altBinomSum (2 ^ η) (m + 1)) by rw [pow_succ]; ring,
        two_mul_altBinomSum_two_pow_succ hη m]; ring]
    refine dvd_sub (dvd_mul_of_dvd_right ih (-2)) ?_
    by_cases hlt : m < 2 ^ η
    · obtain ⟨hdvd, ht_le_η, ht_le_m⟩ := factorization_choose_dvd_and_bounds Nat.prime_two hlt
      rw [show 2 * (4 : ℤ) ^ m = (2 : ℤ) ^ (2 * m + 1) by rw [pow_succ, pow_mul]; norm_num; ring]
      exact (pow_dvd_pow (2 : ℤ) (by omega :
        η + 2 ≤ 2 * m + 1 + (η - (m + 1).factorization 2))).trans
        (by rw [pow_add]; exact mul_dvd_mul dvd_rfl (by exact_mod_cast hdvd))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- For `1 ≤ η` and `2 ≤ ℓ`, `(2 : ℤ) ^ (η + 2 - 2 * ℓ) ∣ altBinomSum (2 ^ η) ℓ`. -/
theorem two_pow_dvd_altBinomSum_two_pow {η ℓ : ℕ} (hη : 1 ≤ η) (hℓ : 2 ≤ ℓ) :
    (2 : ℤ) ^ (η + 2 - 2 * ℓ) ∣ altBinomSum (2 ^ η) ℓ := by
  by_cases hle : η + 2 ≤ 2 * ℓ
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd _
  · have h := two_pow_dvd_four_pow_mul_altBinomSum_two_pow hη hℓ
    rw [show (2 : ℤ) ^ (η + 2) = (4 : ℤ) ^ ℓ * (2 : ℤ) ^ (η + 2 - 2 * ℓ) by
      rw [show (4 : ℤ) ^ ℓ = (2 : ℤ) ^ (2 * ℓ) by rw [pow_mul]; norm_num, ← pow_add,
        Nat.add_sub_of_le (by omega)]] at h
    exact (Int.mul_dvd_mul_iff_left (pow_ne_zero ℓ (by norm_num))).mp h

private lemma zmod_altBinomSum_mul_pow_eq_zero {r η e ℓ s : ℕ} (hη : 1 ≤ η) (he : 2 ≤ e)
    (hℓ : 2 ≤ ℓ) (hexp : r ≤ (e - 2) * ℓ + (η + 2)) :
    (altBinomSum (2 ^ η) ℓ : ZMod (2 ^ r)) * ((2 ^ e * s : ℕ) : ZMod (2 ^ r)) ^ ℓ = 0 := by
  have hdvd : (2 : ℤ) ^ r ∣ (2 : ℤ) ^ (e * ℓ) * altBinomSum (2 ^ η) ℓ := by
    rw [show (2 : ℤ) ^ (e * ℓ) = (2 : ℤ) ^ ((e - 2) * ℓ) * (4 : ℤ) ^ ℓ by
      rw [show (4 : ℤ) ^ ℓ = (2 : ℤ) ^ (2 * ℓ) by rw [pow_mul]; norm_num, ← pow_add, ← add_mul,
        Nat.sub_add_cancel he], mul_assoc]
    exact (pow_dvd_pow (2 : ℤ) hexp).trans (by
      rw [pow_add]; exact mul_dvd_mul dvd_rfl (two_pow_dvd_four_pow_mul_altBinomSum_two_pow hη hℓ))
  have hz : (((2 : ℤ) ^ (e * ℓ) * altBinomSum (2 ^ η) ℓ : ℤ) : ZMod (2 ^ r)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hdvd
  rw [show (altBinomSum (2 ^ η) ℓ : ZMod (2 ^ r)) * ((2 ^ e * s : ℕ) : ZMod (2 ^ r)) ^ ℓ =
      (((2 : ℤ) ^ (e * ℓ) * altBinomSum (2 ^ η) ℓ : ℤ) : ZMod (2 ^ r)) * (s : ZMod (2 ^ r)) ^ ℓ by
    rw [Nat.cast_mul, mul_pow, Nat.cast_pow]; push_cast; rw [← pow_mul]; ring, hz, zero_mul]

/-- For `1 ≤ η`, `r ≤ η + 1`, and `k : ℕ`, `∑_{j=0}^{2^η - 1} (-1 - 4 * k)^j = 0` in
`ZMod (2 ^ r)`. -/
theorem sum_geom_neg_one_sub_four_mul_eq_zero {r η : ℕ} (hη : 1 ≤ η) (hr : r ≤ η + 1) (k : ℕ) :
    ∑ j ∈ Finset.range (2 ^ η), (-1 - 4 * (k : ZMod (2 ^ r))) ^ j = 0 := by
  rw [sum_geom_neg_one_sub]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  match ℓ with
  | 0 => simp [altBinomSum_two_pow_zero hη]
  | 1 =>
    have hz : ((-(2 : ℤ) ^ (η + 1) : ℤ) : ZMod (2 ^ r)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast (pow_dvd_pow (2 : ℤ) hr).neg_right
    rw [altBinomSum_two_pow_one hη, pow_one, show ((-(2 : ℤ) ^ (η - 1) : ℤ) : ZMod (2 ^ r)) *
        (4 * (k : ZMod (2 ^ r))) = ((-(2 : ℤ) ^ (η + 1) : ℤ) : ZMod (2 ^ r)) * k by
      rw [show (4 : ZMod (2 ^ r)) = (2 : ZMod (2 ^ r)) ^ 2 by norm_num]; push_cast
      rw [neg_mul, ← mul_assoc, ← pow_add, show η - 1 + 2 = η + 1 by omega]; ring, hz, zero_mul]
  | ℓ + 2 =>
    simpa [show ((2 ^ 2 * k : ℕ) : ZMod (2 ^ r)) = 4 * (k : ZMod (2 ^ r)) by push_cast; norm_num]
      using zmod_altBinomSum_mul_pow_eq_zero (r := r) (e := 2) (s := k) hη le_rfl (by omega)
        (by omega)

/-- For `1 ≤ η`, `η + 1 < r`, and `u s : ℕ`,
`∑_{j=0}^{2^η - 1} (-1 - 2^(r - η + u) * s)^j = -(2^(r + u - 1) * s)` in `ZMod (2 ^ r)`. -/
theorem sum_geom_neg_one_sub_two_pow_gt {r η u s : ℕ} (hη : 1 ≤ η) (hηr : η + 1 < r) :
    ∑ j ∈ Finset.range (2 ^ η), (-1 - ((2 ^ (r - η + u) * s : ℕ) : ZMod (2 ^ r))) ^ j =
      ((-((2 : ℤ) ^ (r + u - 1) * s) : ℤ) : ZMod (2 ^ r)) := by
  rw [sum_geom_neg_one_sub, Finset.sum_eq_single 1]
  · rw [altBinomSum_two_pow_one hη, pow_one]; push_cast
    rw [neg_mul, ← mul_assoc, ← pow_add, show (η - 1) + (r - η + u) = r + u - 1 by omega]
  · intro ℓ _ hℓ1
    match ℓ with
    | 0 => simp [altBinomSum_two_pow_zero hη]
    | 1 => exact absurd rfl hℓ1
    | ℓ + 2 =>
      have h1 : (r - η + u - 2) * 1 ≤ (r - η + u - 2) * (ℓ + 2) := Nat.mul_le_mul_left _ (by omega)
      exact zmod_altBinomSum_mul_pow_eq_zero (r := r) (e := r - η + u) (s := s) hη (by omega)
        (by omega) (by omega)
  · exact fun h1 ↦ absurd (Finset.mem_range.mpr
      ((show 1 < 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) hη))) h1

end AlternatingBinomSums

end Papers.arxiv_2506_12341
