module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09435.MarkovIntegerPoints

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduced Variant Markov Equation and `A(1, -4)` Integer Points

Formalizes Section 5.2a of Chen--Li, *A cluster theory approach from mutation invariants to
Diophantine equations* (`arXiv:2501.09435`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Quadratic residues** (Lemma 5.4): `sq_mod_three`, `sq_mod_four`, `sq_mod_five`,
   `sq_mod_six`, and square-divisibility helper `dvd_of_sq_dvd_sq`.
2. **Variant reduced Diophantine equation `x₂⁴ + x₁² + 2 x₁ + 1 = k x₁ x₂²`**:
   integrality divisibility (`affine14_sol_div`), Lemma 5.5 (`affine14_reduced_monotonicity`),
   cluster-orbit classification `affine14_solutions_from_one_one` (`[CL24, Lemma 3.12]`), and
   Lemma 5.6 (`exists_reducedLampe_sol_iff`).

## Main declarations

- `Papers.«arxiv-2501.09435».sq_mod_three`, `Papers.«arxiv-2501.09435».sq_mod_four`,
  `Papers.«arxiv-2501.09435».sq_mod_five`, `Papers.«arxiv-2501.09435».sq_mod_six`
- `Papers.«arxiv-2501.09435».dvd_of_sq_dvd_sq`, `Papers.«arxiv-2501.09435».affine14_sol_div`,
  `Papers.«arxiv-2501.09435».affine14_reduced_monotonicity`,
  `Papers.«arxiv-2501.09435».affine14_solutions_from_one_one`,
  `Papers.«arxiv-2501.09435».exists_reducedLampe_sol_iff`

## Formalization notes

None (the proof of Lemma 5.6 in the source has a minor LaTeX `\Cref` label typo citing the
reduced Markov equation instead of the reduced variant equation; its mathematical statement
and proof are completely sound).
-/

public section

namespace Papers.arxiv_2501_09435

section Section5_2a

/-- **Lemma 5.4 (1)**: For any `x : ℕ`, `x² % 3` is `0` or `1`. -/
theorem sq_mod_three (x : ℕ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 3)
  interval_cases (x % 3) <;> decide

/-- **Lemma 5.4 (2)**: For any `x : ℕ`, `x² % 4` is `0` or `1`. -/
theorem sq_mod_four (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases (x % 4) <;> decide

/-- **Lemma 5.4 (3)**: For any `x : ℕ`, `x² % 5` is `0`, `1`, or `4`. -/
theorem sq_mod_five (x : ℕ) : x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 5)
  interval_cases (x % 5) <;> decide

/-- **Lemma 5.4 (4)**: For any `x : ℕ`, `x² % 6` is `0`, `1`, `3`, or `4`. -/
theorem sq_mod_six (x : ℕ) :
    x ^ 2 % 6 = 0 ∨ x ^ 2 % 6 = 1 ∨ x ^ 2 % 6 = 3 ∨ x ^ 2 % 6 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 6)
  interval_cases (x % 6) <;> decide

/-- If `b² ∣ c²` over `ℕ`, then `b ∣ c`. -/
theorem dvd_of_sq_dvd_sq {b c : ℕ} (h : b ^ 2 ∣ c ^ 2) : b ∣ c := by
  by_cases hb : b = 0
  · subst hb; simp at h; simp [h]
  let d := b.gcd c
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero hb)
  have hcop : (b / d).Coprime (c / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hcop2 : ((b / d) ^ 2).Coprime ((c / d) ^ 2) := hcop.pow 2 2
  have hb_eq : b = d * (b / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)).symm
  have hc_eq : c = d * (c / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)).symm
  have hdvd2 : (b / d) ^ 2 ∣ (c / d) ^ 2 := by
    rw [hb_eq, hc_eq, mul_pow, mul_pow] at h
    exact (Nat.mul_dvd_mul_iff_left (sq_pos_of_pos hd_pos)).mp h
  have h1 : (b / d) ^ 2 = 1 := Nat.dvd_one.mp (hcop2 ▸ Nat.dvd_gcd dvd_rfl hdvd2)
  have hb1 : b / d = 1 := by nlinarith
  rw [hb_eq, hb1, mul_one]
  exact Nat.gcd_dvd_right b c

/-- Integrality divisibility for solutions to the `A(1, -4)` equation
`b⁴ + a² + 2a + 1 = k a b²`: `a ∣ b⁴ + 1` and `b ∣ a + 1`. -/
theorem affine14_sol_div {k a b : ℕ} (heq : b ^ 4 + a ^ 2 + 2 * a + 1 = k * a * b ^ 2) :
    a ∣ b ^ 4 + 1 ∧ b ∣ a + 1 := by
  constructor
  · have hsum : (b ^ 4 + 1) + a * (a + 2) = a * (k * b ^ 2) := by linarith
    have hda : a ∣ (b ^ 4 + 1) + a * (a + 2) := ⟨k * b ^ 2, hsum⟩
    exact (Nat.dvd_add_left ⟨a + 2, rfl⟩).mp hda
  · have hsum : (a + 1) ^ 2 + b ^ 2 * b ^ 2 = b ^ 2 * (k * a) := by linarith
    have hdb2 : b ^ 2 ∣ (a + 1) ^ 2 + b ^ 2 * b ^ 2 := ⟨k * a, hsum⟩
    exact dvd_of_sq_dvd_sq ((Nat.dvd_add_left ⟨b ^ 2, rfl⟩).mp hdb2)

/-- **Lemma 5.5**: Monotonicity of the two `A(1, -4)` mutations across the parabola `a = b²` when
`k ≥ 6`, `a > 1`, and `b > 1`. -/
theorem affine14_reduced_monotonicity {k a b : ℕ} (hk : 6 ≤ k) (ha : 1 < a) (hb : 1 < b)
    (heq : b ^ 4 + a ^ 2 + 2 * a + 1 = k * a * b ^ 2) :
    let a' := (b ^ 4 + 1) / a
    let b' := (a + 1) / b
    ((b ^ 2 < a → a' < b ^ 2 ∧ b ^ 2 < a) ∧ (a < b ^ 2 → b ^ 2 < a' ∧ a < b ^ 2)) ∧
    ((b ^ 2 < a → a < b' ^ 2 ∧ b ^ 2 < a) ∧ (a < b ^ 2 → a < b ^ 2 ∧ b' ^ 2 < a)) := by
  obtain ⟨hda, hdb⟩ := affine14_sol_div heq
  set a' := (b ^ 4 + 1) / a
  set b' := (a + 1) / b
  have ha'_mul : a * a' = b ^ 4 + 1 := Nat.mul_div_cancel' hda
  have hb'_mul : b * b' = a + 1 := Nat.mul_div_cancel' hdb
  have hb'_pos : 0 < b' := by nlinarith
  refine ⟨⟨fun hgt ↦ ⟨?_, hgt⟩, fun hlt ↦ ⟨?_, hlt⟩⟩,
    ⟨fun hgt ↦ ⟨?_, hgt⟩, fun hlt ↦ ⟨hlt, ?_⟩⟩⟩
  · by_contra hle
    rw [not_lt] at hle
    have h1 : (b ^ 2 + 1) * b ^ 2 ≤ a * a' := Nat.mul_le_mul (by omega) hle
    nlinarith
  · by_contra hle
    rw [not_lt] at hle
    have h1 : a * b ^ 2 < b ^ 4 + 1 := by
      have := Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < b ^ 2)
      nlinarith
    have h2 : a * a' ≤ a * b ^ 2 := by nlinarith
    omega
  · have hmul2 : b' ^ 2 * b ^ 2 = (a + 1) ^ 2 := by
      calc b' ^ 2 * b ^ 2 = (b * b') ^ 2 := by ring
        _ = (a + 1) ^ 2 := by rw [hb'_mul]
    by_contra hle
    rw [not_lt] at hle
    have h1 : b' ^ 2 * b ^ 2 ≤ a * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hle
    nlinarith
  · have hle : b' ≤ b := by nlinarith
    have hsum_b : b ^ 2 + b' ^ 2 = k * a := by
      have hmul_b2 : b ^ 2 * (b ^ 2 + b' ^ 2) = b ^ 2 * (k * a) := by
        calc b ^ 2 * (b ^ 2 + b' ^ 2) = b ^ 4 + (b * b') ^ 2 := by ring
          _ = b ^ 4 + (a + 1) ^ 2 := by rw [hb'_mul]
          _ = b ^ 2 * (k * a) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by nlinarith) hmul_b2
    have hne : b' ≠ b := by
      intro hbb
      rw [hbb] at hsum_b hb'_mul
      have hb2_eq : b ^ 2 = a + 1 := by nlinarith
      nlinarith
    have hlt_b : b' < b := lt_of_le_of_ne hle hne
    have hle_a : b' ^ 2 ≤ a := by
      have hb'2_lt : b' ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hlt_b (by decide)
      have hb'4 : b' ^ 4 < (a + 1) ^ 2 := by
        calc b' ^ 4 = b' ^ 2 * b' ^ 2 := by ring
          _ < b ^ 2 * b' ^ 2 := Nat.mul_lt_mul_of_pos_right hb'2_lt (sq_pos_of_pos hb'_pos)
          _ = (b * b') ^ 2 := by ring
          _ = (a + 1) ^ 2 := by rw [hb'_mul]
      nlinarith
    have hne_a : b' ^ 2 ≠ a := by
      intro ha_eq
      rw [ha_eq] at hsum_b
      have hmul_eq : (k - 1) * a ^ 2 = (a + 1) ^ 2 := by
        have h1 : b ^ 2 = (k - 1) * a := by zify [show 1 ≤ k by omega]; linarith
        calc (k - 1) * a ^ 2 = (k - 1) * a * a := by ring
          _ = b ^ 2 * b' ^ 2 := by rw [h1, ha_eq]
          _ = (b * b') ^ 2 := by ring
          _ = (a + 1) ^ 2 := by rw [hb'_mul]
      zify [show 1 ≤ k by omega] at hmul_eq
      nlinarith
    exact lt_of_le_of_ne hle_a hne_a

/-- Characterization of positive integer solutions to `x₂⁴ + x₁² + 2 x₁ + 1 = 5 x₁ x₂²` as the
`A(1, -4)` cluster mutation orbit of `(1, 1)` (`[CL24, Lemma 3.12]`). -/
theorem affine14_solutions_from_one_one (x₁ x₂ : ℕ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    x₂ ^ 4 + x₁ ^ 2 + 2 * x₁ + 1 = 5 * x₁ * x₂ ^ 2 ↔ IsAffine14Orbit (1, 1) (x₁, x₂) := by
  constructor
  · intro heq
    induction hsum : x₁ + x₂ using Nat.strong_induction_on generalizing x₁ x₂ with
    | ind S ih =>
      have heqz : (x₂ : ℤ) ^ 4 + (x₁ : ℤ) ^ 2 + 2 * (x₁ : ℤ) + 1 =
          5 * (x₁ : ℤ) * (x₂ : ℤ) ^ 2 := by exact_mod_cast heq
      rcases lt_trichotomy x₁ (x₂ ^ 2) with hlt | heq_sq | hgt
      · obtain ⟨_, hdb⟩ := affine14_sol_div heq
        let x₂' := (x₁ + 1) / x₂
        have hx₂'_mul : x₂ * x₂' = x₁ + 1 := Nat.mul_div_cancel' hdb
        have hx₂'_pos : 0 < x₂' := by nlinarith
        have hx₂'_le : x₂' ≤ x₂ := by nlinarith
        have hx₂'_ne : x₂' ≠ x₂ := by
          intro hxx
          rw [hxx] at hx₂'_mul
          have : x₂ ^ 4 + (x₁ + 1) ^ 2 = 5 * x₁ * x₂ ^ 2 := by linarith
          nlinarith
        have hx₂'_lt : x₂' < x₂ := lt_of_le_of_ne hx₂'_le hx₂'_ne
        have hsum_b : x₂ ^ 2 + x₂' ^ 2 = 5 * x₁ := by
          have : x₂ ^ 2 * (x₂ ^ 2 + x₂' ^ 2) = x₂ ^ 2 * (5 * x₁) := by
            calc x₂ ^ 2 * (x₂ ^ 2 + x₂' ^ 2) = x₂ ^ 4 + (x₂ * x₂') ^ 2 := by ring
              _ = x₂ ^ 4 + (x₁ + 1) ^ 2 := by rw [hx₂'_mul]
              _ = x₂ ^ 2 * (5 * x₁) := by linarith
          exact Nat.eq_of_mul_eq_mul_left (by nlinarith) this
        have heq' : x₂' ^ 4 + x₁ ^ 2 + 2 * x₁ + 1 = 5 * x₁ * x₂' ^ 2 := by
          calc x₂' ^ 4 + x₁ ^ 2 + 2 * x₁ + 1 = x₂' ^ 4 + (x₁ + 1) ^ 2 := by ring
            _ = x₂' ^ 4 + (x₂ * x₂') ^ 2 := by rw [hx₂'_mul]
            _ = x₂' ^ 2 * (x₂ ^ 2 + x₂' ^ 2) := by ring
            _ = x₂' ^ 2 * (5 * x₁) := by rw [hsum_b]
            _ = 5 * x₁ * x₂' ^ 2 := by ring
        have horb' := ih (x₁ + x₂') (by omega) x₁ x₂' hx₁ hx₂'_pos heq' rfl
        have hstep := isAffine14Orbit_step_one_gen horb'
        have hmut : ((x₁ : ℚ) + 1) / (x₂' : ℚ) = (x₂ : ℚ) := by
          rw [div_eq_iff (Nat.cast_ne_zero.mpr hx₂'_pos.ne')]
          exact_mod_cast hx₂'_mul.symm
        simpa [hmut] using hstep
      · have hx₂_one : x₂ = 1 := by
          rw [heq_sq] at heq
          nlinarith
        subst hx₂_one
        have hx₁_one : x₁ = 1 := by simpa using heq_sq
        subst hx₁_one
        rw [isAffine14Orbit_iff]
        refine ⟨[], ?_⟩
        ext i
        fin_cases i <;> simp
      · have hlt_mul : x₁ + 2 < 5 * x₂ ^ 2 := by nlinarith
        let x₁' := 5 * x₂ ^ 2 - x₁ - 2
        have hx₁'_pos : 0 < x₁' := by dsimp [x₁']; omega
        have hx₁'z : (x₁' : ℤ) = 5 * (x₂ : ℤ) ^ 2 - (x₁ : ℤ) - 2 := by
          have hlt1 : x₁ ≤ 5 * x₂ ^ 2 := by omega
          have hlt2 : 2 ≤ 5 * x₂ ^ 2 - x₁ := by omega
          dsimp [x₁']; zify [hlt2, hlt1]
        have hx₁'_mul : x₁ * x₁' = x₂ ^ 4 + 1 := by
          have hz : (x₁ : ℤ) * (x₁' : ℤ) = (x₂ : ℤ) ^ 4 + 1 := by
            rw [hx₁'z]
            linear_combination -heqz
          exact_mod_cast hz
        have hx₁'_lt : x₁' < x₁ := by
          by_contra hle
          have : x₁ ^ 2 ≤ x₁ * x₁' := by nlinarith
          nlinarith
        have heq' : x₂ ^ 4 + x₁' ^ 2 + 2 * x₁' + 1 = 5 * x₁' * x₂ ^ 2 := by
          have hz : (x₂ : ℤ) ^ 4 + (x₁' : ℤ) ^ 2 + 2 * (x₁' : ℤ) + 1 =
              5 * (x₁' : ℤ) * (x₂ : ℤ) ^ 2 := by
            rw [hx₁'z]
            linear_combination heqz
          exact_mod_cast hz
        have horb' := ih (x₁' + x₂) (by omega) x₁' x₂ hx₁'_pos hx₂ heq' rfl
        have hstep := isAffine14Orbit_step_zero_gen horb'
        have hmut : ((x₂ : ℚ) ^ 4 + 1) / (x₁' : ℚ) = (x₁ : ℚ) := by
          rw [div_eq_iff (Nat.cast_ne_zero.mpr hx₁'_pos.ne')]
          exact_mod_cast hx₁'_mul.symm
        simpa [hmut] using hstep
  · rw [isAffine14Orbit_iff]
    rintro ⟨w, hw⟩
    have hinv := affine14_invariant_mutateWord
      (x₀ := fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 1)
      (fun i ↦ by fin_cases i <;> exact zero_lt_one) w
    dsimp only at hinv
    rw [hw] at hinv
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [h10, ↓reduceIte, one_pow, mul_one] at hinv
    have hq1 : (x₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₁.ne'
    have hq2 : (x₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₂.ne'
    have hmul : (x₂ : ℚ) ^ 4 + (x₁ : ℚ) ^ 2 + 2 * (x₁ : ℚ) + 1 =
        5 * (x₁ : ℚ) * (x₂ : ℚ) ^ 2 := by
      have hdiv := div_eq_iff (mul_ne_zero hq1 (pow_ne_zero 2 hq2)) |>.mp hinv
      linear_combination hdiv
    exact_mod_cast hmul

private lemma no_reducedLampe_k_three {a b : ℕ} (_hb : 0 < b)
    (heq : b ^ 4 + a ^ 2 + 2 * a + 1 = 3 * a * b ^ 2) : False := by
  obtain ⟨_, hdb⟩ := affine14_sol_div heq
  let b₂ := (a + 1) / b
  have hmul : b * b₂ = a + 1 := Nat.mul_div_cancel' hdb
  have hsum : b ^ 2 + b₂ ^ 2 = 3 * a := by
    have hsq : b ^ 2 * (b ^ 2 + b₂ ^ 2) = b ^ 2 * (3 * a) := by
      calc b ^ 2 * (b ^ 2 + b₂ ^ 2) = b ^ 4 + (b * b₂) ^ 2 := by ring
        _ = b ^ 4 + (a + 1) ^ 2 := by rw [hmul]
        _ = b ^ 2 * (3 * a) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by nlinarith) hsq
  let s := Int.natAbs ((b : ℤ) - (b₂ : ℤ))
  have ha_eq : a = s ^ 2 + 2 := by
    have hs2 : (s : ℤ) ^ 2 = ((b : ℤ) - (b₂ : ℤ)) ^ 2 := Int.natAbs_sq _
    have hsumz : (b : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = 3 * (a : ℤ) := by exact_mod_cast hsum
    have hmulz : (b : ℤ) * (b₂ : ℤ) = (a : ℤ) + 1 := by exact_mod_cast hmul
    have hz : (a : ℤ) = (s : ℤ) ^ 2 + 2 := by linear_combination -hs2 - hsumz + 2 * hmulz
    exact_mod_cast hz
  let h := b + b₂
  have hh2 : h ^ 2 = 5 * s ^ 2 + 12 := by
    have hsumz : (b : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = 3 * (a : ℤ) := by exact_mod_cast hsum
    have hmulz : (b : ℤ) * (b₂ : ℤ) = (a : ℤ) + 1 := by exact_mod_cast hmul
    have haz : (a : ℤ) = (s : ℤ) ^ 2 + 2 := by exact_mod_cast ha_eq
    have hz : (h : ℤ) ^ 2 = 5 * (s : ℤ) ^ 2 + 12 := by
      dsimp [h]
      linear_combination hsumz + 2 * hmulz + 5 * haz
    exact_mod_cast hz
  have hmod3 : h ^ 2 % 3 = (2 * (s ^ 2 % 3)) % 3 := by
    rw [hh2]
    omega
  have hs3 : s ^ 2 % 3 = 0 := by
    rcases sq_mod_three h with h0 | h1 <;> rcases sq_mod_three s with s0 | s1 <;> omega
  have hh3 : h ^ 2 % 3 = 0 := by omega
  have hsdvd3 : s % 3 = 0 := by
    rw [Nat.pow_mod] at hs3
    have := Nat.mod_lt s (by decide : 0 < 3)
    interval_cases (s % 3) <;> simp_all
  have hhdvd3 : h % 3 = 0 := by
    rw [Nat.pow_mod] at hh3
    have := Nat.mod_lt h (by decide : 0 < 3)
    interval_cases (h % 3) <;> simp_all
  have hs9 : s ^ 2 % 9 = 0 := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsdvd3
    have : s ^ 2 = 9 * q ^ 2 := by rw [hq]; ring
    rw [this, Nat.mul_mod_right]
  have hh9 : h ^ 2 % 9 = 0 := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hhdvd3
    have : h ^ 2 = 9 * q ^ 2 := by rw [hq]; ring
    rw [this, Nat.mul_mod_right]
  have hmod9 : h ^ 2 % 9 = (5 * s ^ 2 + 12) % 9 := congrArg (· % 9) hh2
  omega

private lemma no_reducedLampe_k_four {a b : ℕ} (ha : 0 < a) (_hb : 0 < b)
    (heq : b ^ 4 + a ^ 2 + 2 * a + 1 = 4 * a * b ^ 2) : False := by
  obtain ⟨_, hdb⟩ := affine14_sol_div heq
  let b₂ := (a + 1) / b
  have hmul : b * b₂ = a + 1 := Nat.mul_div_cancel' hdb
  have hsum : b ^ 2 + b₂ ^ 2 = 4 * a := by
    have hsq : b ^ 2 * (b ^ 2 + b₂ ^ 2) = b ^ 2 * (4 * a) := by
      calc b ^ 2 * (b ^ 2 + b₂ ^ 2) = b ^ 4 + (b * b₂) ^ 2 := by ring
        _ = b ^ 4 + (a + 1) ^ 2 := by rw [hmul]
        _ = b ^ 2 * (4 * a) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by nlinarith) hsq
  let d := Int.natAbs ((b : ℤ) - (b₂ : ℤ))
  have hd_sq : d ^ 2 = 2 * (a - 1) := by
    have hs2 : (d : ℤ) ^ 2 = ((b : ℤ) - (b₂ : ℤ)) ^ 2 := Int.natAbs_sq _
    have hsumz : (b : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = 4 * (a : ℤ) := by exact_mod_cast hsum
    have hmulz : (b : ℤ) * (b₂ : ℤ) = (a : ℤ) + 1 := by exact_mod_cast hmul
    have hz : (d : ℤ) ^ 2 = 2 * ((a : ℤ) - 1) := by linear_combination hs2 + hsumz - 2 * hmulz
    have : (d : ℤ) ^ 2 = 2 * ((a - 1 : ℕ) : ℤ) := by zify [ha]; exact hz
    exact_mod_cast this
  have hd_even : d % 2 = 0 := by
    have hmod2 := congrArg (· % 2) hd_sq
    rw [Nat.pow_mod] at hmod2
    have := Nat.mod_lt d (by decide : 0 < 2)
    interval_cases (d % 2) <;> omega
  let s := d / 2
  have hd_eq : d = 2 * s := by omega
  have ha_eq : a = 2 * s ^ 2 + 1 := by
    have h4 : 4 * s ^ 2 = 2 * (a - 1) := by
      calc 4 * s ^ 2 = (2 * s) ^ 2 := by ring
        _ = d ^ 2 := by rw [hd_eq]
        _ = 2 * (a - 1) := hd_sq
    have h2 : 2 * s ^ 2 = a - 1 := by linarith
    omega
  have hsum_sq : (b + b₂) ^ 2 = 4 * (3 * s ^ 2 + 2) := by
    calc (b + b₂) ^ 2 = b ^ 2 + b₂ ^ 2 + 2 * (b * b₂) := by ring
      _ = 4 * a + 2 * (a + 1) := by rw [hsum, hmul]
      _ = 4 * (3 * s ^ 2 + 2) := by rw [ha_eq]; ring
  have hbb_even : (b + b₂) % 2 = 0 := by
    have hmod2 := congrArg (· % 2) hsum_sq
    rw [Nat.pow_mod] at hmod2
    have := Nat.mod_lt (b + b₂) (by decide : 0 < 2)
    interval_cases ((b + b₂) % 2) <;> omega
  let h := (b + b₂) / 2
  have hbb_eq : b + b₂ = 2 * h := by omega
  have hh_sq : h ^ 2 = 3 * s ^ 2 + 2 := by
    rw [hbb_eq] at hsum_sq
    linarith
  have hmod3 : h ^ 2 % 3 = 2 := by
    rw [hh_sq]
    omega
  rcases sq_mod_three h with h0 | h1 <;> omega

private lemma exists_boundary_reducedLampe_aux {k : ℕ} (hk : 6 ≤ k) :
    ∀ S a b : ℕ, a + b = S → 0 < a → 0 < b →
      b ^ 4 + a ^ 2 + 2 * a + 1 = k * a * b ^ 2 →
      ∃ a₀ b₀ : ℕ, 0 < a₀ ∧ 0 < b₀ ∧ (a₀ = 1 ∨ b₀ = 1) ∧
        b₀ ^ 4 + a₀ ^ 2 + 2 * a₀ + 1 = k * a₀ * b₀ ^ 2 := by
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro a b hsum ha hb heq
    by_cases ha1 : a = 1
    · exact ⟨a, b, ha, hb, Or.inl ha1, heq⟩
    by_cases hb1 : b = 1
    · exact ⟨a, b, ha, hb, Or.inr hb1, heq⟩
    have ha2 : 1 < a := by omega
    have hb2 : 1 < b := by omega
    have hne : a ≠ b ^ 2 := by
      intro hsq
      rw [← hsq] at heq
      nlinarith
    obtain ⟨hda, hdb⟩ := affine14_sol_div heq
    have hmono := affine14_reduced_monotonicity hk ha2 hb2 heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let b' := (a + 1) / b
      have hb'_mul : b * b' = a + 1 := Nat.mul_div_cancel' hdb
      have hb'_pos : 0 < b' := by nlinarith
      have hb'_sq_lt : b' ^ 2 < a := (hmono.2.2 hlt).2
      have hb'_lt : b' < b := by nlinarith
      have hsum_b : b ^ 2 + b' ^ 2 = k * a := by
        have : b ^ 2 * (b ^ 2 + b' ^ 2) = b ^ 2 * (k * a) := by
          calc b ^ 2 * (b ^ 2 + b' ^ 2) = b ^ 4 + (b * b') ^ 2 := by ring
            _ = b ^ 4 + (a + 1) ^ 2 := by rw [hb'_mul]
            _ = b ^ 2 * (k * a) := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by nlinarith) this
      have heq' : b' ^ 4 + a ^ 2 + 2 * a + 1 = k * a * b' ^ 2 := by
        calc b' ^ 4 + a ^ 2 + 2 * a + 1 = b' ^ 4 + (a + 1) ^ 2 := by ring
          _ = b' ^ 4 + (b * b') ^ 2 := by rw [hb'_mul]
          _ = b' ^ 2 * (b ^ 2 + b' ^ 2) := by ring
          _ = b' ^ 2 * (k * a) := by rw [hsum_b]
          _ = k * a * b' ^ 2 := by ring
      exact ih (a + b') (by omega) a b' rfl ha hb'_pos heq'
    · let a' := (b ^ 4 + 1) / a
      have ha'_mul : a * a' = b ^ 4 + 1 := Nat.mul_div_cancel' hda
      have ha'_pos : 0 < a' := by nlinarith
      have ha'_lt : a' < a := (hmono.1.1 hgt).1.trans hgt
      have hsum_a : a + a' + 2 = k * b ^ 2 := by
        have : a * (a + a' + 2) = a * (k * b ^ 2) := by
          calc a * (a + a' + 2) = a ^ 2 + 2 * a + a * a' := by ring
            _ = a ^ 2 + 2 * a + (b ^ 4 + 1) := by rw [ha'_mul]
            _ = a * (k * b ^ 2) := by linarith
        exact Nat.eq_of_mul_eq_mul_left ha this
      have heq' : b ^ 4 + a' ^ 2 + 2 * a' + 1 = k * a' * b ^ 2 := by
        calc b ^ 4 + a' ^ 2 + 2 * a' + 1 = a * a' + a' ^ 2 + 2 * a' := by rw [ha'_mul]; ring
          _ = a' * (a + a' + 2) := by ring
          _ = a' * (k * b ^ 2) := by rw [hsum_a]
          _ = k * a' * b ^ 2 := by ring
      exact ih (a' + b) (by omega) a' b rfl ha'_pos hb heq'

private lemma exists_boundary_reducedLampe_of_ge_six {k a b : ℕ} (hk : 6 ≤ k) (ha : 0 < a)
    (hb : 0 < b) (heq : b ^ 4 + a ^ 2 + 2 * a + 1 = k * a * b ^ 2) :
    ∃ a₀ b₀ : ℕ, 0 < a₀ ∧ 0 < b₀ ∧ (a₀ = 1 ∨ b₀ = 1) ∧
      b₀ ^ 4 + a₀ ^ 2 + 2 * a₀ + 1 = k * a₀ * b₀ ^ 2 :=
  exists_boundary_reducedLampe_aux hk (a + b) a b rfl ha hb heq

private lemma no_reducedLampe_k_ge_six {k a b : ℕ} (hk : 6 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (heq : b ^ 4 + a ^ 2 + 2 * a + 1 = k * a * b ^ 2) : False := by
  obtain ⟨a₀, b₀, _, _, ha1 | hb1, heq0⟩ :=
    exists_boundary_reducedLampe_of_ge_six hk ha hb heq
  · rw [ha1, one_pow] at heq0
    let m : ℕ := Int.natAbs (2 * (b₀ : ℤ) ^ 2 - (k : ℤ))
    have hm_sq : m ^ 2 + 16 = k ^ 2 := by
      have hz : (m : ℤ) ^ 2 = (2 * (b₀ : ℤ) ^ 2 - (k : ℤ)) ^ 2 := Int.natAbs_sq _
      have heqz : (b₀ : ℤ) ^ 4 + 1 + 2 * 1 + 1 = (k : ℤ) * 1 * (b₀ : ℤ) ^ 2 := by
        exact_mod_cast heq0
      have hmz : (m : ℤ) ^ 2 + 16 = (k : ℤ) ^ 2 := by linear_combination hz + 4 * heqz
      exact_mod_cast hmz
    have hm_lt : m < k := by nlinarith
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hm_lt) with hm | hm
    · have h1 : (k - 1) ^ 2 + 16 = k ^ 2 := by rw [← hm]; exact hm_sq
      zify [show 1 ≤ k by omega] at h1
      have : 2 * (k : ℤ) = 17 := by linear_combination -h1
      omega
    · have : m ≤ k - 2 := by omega
      have : m ^ 2 ≤ (k - 2) ^ 2 := Nat.pow_le_pow_left this 2
      have : (k - 2) ^ 2 + 16 < k ^ 2 := by zify [show 2 ≤ k by omega]; nlinarith
      omega
  · rw [hb1, one_pow] at heq0
    let n : ℕ := Int.natAbs (2 * (a₀ : ℤ) - ((k : ℤ) - 2))
    have hn_sq : n ^ 2 + 8 = (k - 2) ^ 2 := by
      have hz : (n : ℤ) ^ 2 = (2 * (a₀ : ℤ) - ((k : ℤ) - 2)) ^ 2 := Int.natAbs_sq _
      have heqz : (1 : ℤ) + (a₀ : ℤ) ^ 2 + 2 * (a₀ : ℤ) + 1 = (k : ℤ) * (a₀ : ℤ) * 1 := by
        exact_mod_cast heq0
      have hnz : (n : ℤ) ^ 2 + 8 = ((k : ℤ) - 2) ^ 2 := by linear_combination hz + 4 * heqz
      have hkz : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      exact_mod_cast (by rwa [← hkz] at hnz : (n : ℤ) ^ 2 + 8 = ((k - 2 : ℕ) : ℤ) ^ 2)
    have hn_lt : n < k - 2 := by nlinarith
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hn_lt) with hn | hn
    · have h1 : (k - 3) ^ 2 + 8 = (k - 2) ^ 2 := by
        rw [show k - 3 = k - 2 - 1 by omega, ← hn]; exact hn_sq
      have hkz2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      have hkz3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
      have hz : ((k : ℤ) - 3) ^ 2 + 8 = ((k : ℤ) - 2) ^ 2 := by
        rw [← hkz2, ← hkz3]; exact_mod_cast h1
      have : 2 * (k : ℤ) = 13 := by linear_combination -hz
      omega
    · have hle : n ≤ k - 4 := by omega
      have hsq : n ^ 2 ≤ (k - 4) ^ 2 := Nat.pow_le_pow_left hle 2
      have hlt : (k - 4) ^ 2 + 8 < (k - 2) ^ 2 := by
        have hkz2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
        have hkz4 : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
        have hz : ((k : ℤ) - 4) ^ 2 + 8 < ((k : ℤ) - 2) ^ 2 := by nlinarith
        rw [← hkz2, ← hkz4] at hz
        exact_mod_cast hz
      omega

/-- **Lemma 5.6**: The reduced variant Markov equation `x₂⁴ + x₁² + 2 x₁ + 1 = k x₁ x₂²` admits
a positive integer solution if and only if `k = 5`. -/
theorem exists_reducedLampe_sol_iff (k : ℕ) :
    (∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ x₂ ^ 4 + x₁ ^ 2 + 2 * x₁ + 1 = k * x₁ * x₂ ^ 2) ↔
      k = 5 := by
  constructor
  · rintro ⟨a, b, ha, hb, heq⟩
    by_cases hk0 : k = 0
    · subst hk0; simp at heq
    by_cases hk12 : k = 1 ∨ k = 2
    · rcases hk12 with rfl | rfl <;> nlinarith [sq_nonneg ((b : ℤ) ^ 2 - (a : ℤ))]
    by_cases hk3 : k = 3
    · subst hk3; exact absurd heq (no_reducedLampe_k_three hb)
    by_cases hk4 : k = 4
    · subst hk4; exact absurd heq (no_reducedLampe_k_four ha hb)
    by_cases hk5 : k = 5
    · exact hk5
    have hk6 : 6 ≤ k := by omega
    exact absurd heq (no_reducedLampe_k_ge_six hk6 ha hb)
  · rintro rfl
    exact ⟨1, 1, zero_lt_one, zero_lt_one, by norm_num⟩

end Section5_2a

end Papers.arxiv_2501_09435
