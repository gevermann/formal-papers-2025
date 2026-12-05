module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iwan Praton, Weiran Zeng, "Amicable
   Triangle and Rectangles on the Integer Lattice", arXiv:2503.20458,
   https://arxiv.org/abs/2503.20458. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Set.Image

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Rationality of Sums of Natural Square Roots

This module proves, under standard Lean axioms, that if a finite positive-weighted rational
linear combination of square roots of natural numbers is rational, then each summand has a
natural square root (equivalently, each radicand is a perfect square). It also provides the
elementary self-contained proofs for sums of two and three natural square roots.

## Main declarations

- `exists_sq_eq_of_sqrt_mem_rat`, `exists_natCast_eq_sqrt_of_mem_rat`: rationality of `Real.sqrt n`
  for `n : ℕ` implies `n` is a square of a natural number.
- `exists_sq_eq_of_sqrt_add_sqrt_mem_rat`: elementary proof that if `Real.sqrt x + Real.sqrt y`
  is rational for `x y : ℕ`, then `x` and `y` are squares.
- `exists_sq_eq_of_sqrt_add_sqrt_add_sqrt_mem_rat`: elementary proof that if
  `Real.sqrt a + Real.sqrt b + Real.sqrt c` is rational for `a b c : ℕ`, then `a`, `b`, and `c`
  are squares.
- `exists_sq_eq_of_sum_rat_mul_sqrt_mem_rat`,
  `exists_natCast_eq_sqrt_of_sum_rat_mul_sqrt_mem_rat`: if a finite sum of `Real.sqrt (a i)`
  with positive rational coefficients is rational, then every `a i` is a square and every
  `Real.sqrt (a i)` is a natural number.

## Source correspondence

- `main.tex` (`\label{lemma1}`, Section "Triangles"):
  - Paragraph 2 (general finite sum of natural square roots):
    `exists_sq_eq_of_sum_rat_mul_sqrt_mem_rat`,
    `exists_natCast_eq_sqrt_of_sum_rat_mul_sqrt_mem_rat`.
  - Paragraph 3 (elementary proof for two square roots):
    `exists_sq_eq_of_sqrt_add_sqrt_mem_rat`.
  - Paragraph 4 (elementary proof for three square roots):
    `exists_sq_eq_of_sqrt_add_sqrt_add_sqrt_mem_rat`.
  - Single natural square root reduction: `exists_sq_eq_of_sqrt_mem_rat`,
    `exists_natCast_eq_sqrt_of_mem_rat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_20458

/-- If `n : ℕ` has a rational square root in `ℝ`, then `n` is the square of a natural number. -/
theorem exists_sq_eq_of_sqrt_mem_rat {n : ℕ}
    (h : Real.sqrt n ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ k : ℕ, k ^ 2 = n := by
  obtain ⟨r, hr⟩ := h
  have hr_sq : r ^ 2 = n := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_pow, hr, Real.sq_sqrt n.cast_nonneg, Rat.cast_natCast]
  have hnum_den : (r.num : ℚ) ^ 2 = (n : ℚ) * (r.den : ℚ) ^ 2 := by
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    calc
      (r.num : ℚ) ^ 2 = ((r.num : ℚ) / r.den) ^ 2 * (r.den : ℚ) ^ 2 := by
        field_simp
      _ = r ^ 2 * (r.den : ℚ) ^ 2 := by rw [Rat.num_div_den]
      _ = (n : ℚ) * (r.den : ℚ) ^ 2 := by rw [hr_sq]
  have hz : r.num ^ 2 = (n : ℤ) * (r.den : ℤ) ^ 2 := by
    exact_mod_cast hnum_den
  have hnat : r.num.natAbs ^ 2 = n * r.den ^ 2 := by
    have habs := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  have hden_dvd : r.den ∣ r.num.natAbs :=
    (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨n, by rw [hnat, mul_comm]⟩
  have hdvd_gcd : r.den ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hden_dvd dvd_rfl
  rw [r.reduced] at hdvd_gcd
  have hden_one : r.den = 1 := Nat.dvd_one.mp hdvd_gcd
  exact ⟨r.num.natAbs, by rw [hnat, hden_one, one_pow, mul_one]⟩

/-- If `n : ℕ` has a rational square root in `ℝ`, then `Real.sqrt n` equals a natural number. -/
theorem exists_natCast_eq_sqrt_of_mem_rat {n : ℕ}
    (h : Real.sqrt n ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ k : ℕ, Real.sqrt n = k := by
  obtain ⟨k, hk⟩ := exists_sq_eq_of_sqrt_mem_rat h
  exact ⟨k, by rw [← hk, Nat.cast_pow, Real.sqrt_sq k.cast_nonneg]⟩

/-- If the sum of square roots of two natural numbers is rational, then both natural numbers
are squares. -/
theorem exists_sq_eq_of_sqrt_add_sqrt_mem_rat {x y : ℕ}
    (h : Real.sqrt x + Real.sqrt y ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    (∃ m : ℕ, m ^ 2 = x) ∧ (∃ n : ℕ, n ^ 2 = y) := by
  obtain ⟨q, hq⟩ := h
  by_cases hq0 : q = 0
  · subst hq0
    rw [Rat.cast_zero] at hq
    have hx0 : Real.sqrt x = 0 := by linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    have hy0 : Real.sqrt y = 0 := by linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    refine ⟨exists_sq_eq_of_sqrt_mem_rat ⟨0, by simp [hx0]⟩,
      exists_sq_eq_of_sqrt_mem_rat ⟨0, by simp [hy0]⟩⟩
  · set r : ℚ := ((x : ℚ) - y) / q
    have hq_ne : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    have hdiff : Real.sqrt x - Real.sqrt y = (r : ℝ) := by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast]
      refine eq_div_of_mul_eq hq_ne ?_
      calc
        (Real.sqrt x - Real.sqrt y) * (q : ℝ)
            = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by rw [hq]
        _ = Real.sqrt x ^ 2 - Real.sqrt y ^ 2 := by ring
        _ = (x : ℝ) - y := by rw [Real.sq_sqrt x.cast_nonneg, Real.sq_sqrt y.cast_nonneg]
    have hx_rat : Real.sqrt x ∈ Set.range (Rat.cast : ℚ → ℝ) := by
      refine ⟨(q + r) / 2, ?_⟩
      push_cast
      linarith [hq, hdiff]
    have hy_rat : Real.sqrt y ∈ Set.range (Rat.cast : ℚ → ℝ) := by
      refine ⟨(q - r) / 2, ?_⟩
      push_cast
      linarith [hq, hdiff]
    exact ⟨exists_sq_eq_of_sqrt_mem_rat hx_rat, exists_sq_eq_of_sqrt_mem_rat hy_rat⟩

/-- If the sum of square roots of three natural numbers is rational, then all three natural
numbers are squares. -/
theorem exists_sq_eq_of_sqrt_add_sqrt_add_sqrt_mem_rat {a b c : ℕ}
    (h : Real.sqrt a + Real.sqrt b + Real.sqrt c ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    (∃ m : ℕ, m ^ 2 = a) ∧ (∃ n : ℕ, n ^ 2 = b) ∧ (∃ k : ℕ, k ^ 2 = c) := by
  obtain ⟨d, hd⟩ := h
  by_cases hd0 : d = 0
  · subst hd0
    rw [Rat.cast_zero] at hd
    have ha0 : Real.sqrt a = 0 := by
      linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]
    have hb0 : Real.sqrt b = 0 := by
      linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]
    have hc0 : Real.sqrt c = 0 := by
      linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]
    exact ⟨exists_sq_eq_of_sqrt_mem_rat ⟨0, by simp [ha0]⟩,
      exists_sq_eq_of_sqrt_mem_rat ⟨0, by simp [hb0]⟩,
      exists_sq_eq_of_sqrt_mem_rat ⟨0, by simp [hc0]⟩⟩
  · have hd_nonneg_real : (0 : ℝ) ≤ (d : ℝ) := by
      rw [hd]
      positivity
    have hd_pos : 0 < d := lt_of_le_of_ne (Rat.cast_nonneg.mp hd_nonneg_real) (Ne.symm hd0)
    set p : ℕ := d.num.natAbs
    set q : ℕ := d.den
    have hp_pos : 0 < p := Int.natAbs_pos.mpr (Rat.num_pos.mpr hd_pos).ne'
    have hqd_eq_p : (q : ℝ) * (d : ℝ) = (p : ℝ) := by
      have hp_int : (p : ℤ) = d.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hd_pos).le
      have hqd_rat : (q : ℚ) * d = (p : ℚ) := by
        have hden_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_nz
        calc
          (q : ℚ) * d = (q : ℚ) * ((d.num : ℚ) / q) := by rw [Rat.num_div_den]
          _ = (d.num : ℚ) := by field_simp
          _ = (p : ℚ) := by exact_mod_cast hp_int.symm
      exact_mod_cast hqd_rat
    have hsq_id : (Real.sqrt a + Real.sqrt b) ^ 2 = ((d : ℝ) - Real.sqrt c) ^ 2 := by
      have hab : Real.sqrt a + Real.sqrt b = (d : ℝ) - Real.sqrt c := by linarith [hd]
      rw [hab]
    have h_two_sum :
        Real.sqrt ((q ^ 2 * (a * b) : ℕ) : ℝ) + Real.sqrt ((p ^ 2 * c : ℕ) : ℝ) ∈
          Set.range (Rat.cast : ℚ → ℝ) := by
      refine ⟨(q : ℚ) * (d ^ 2 + c - a - b) / 2, ?_⟩
      have h1 :
          Real.sqrt ((q ^ 2 * (a * b) : ℕ) : ℝ) = (q : ℝ) * (Real.sqrt a * Real.sqrt b) := by
        push_cast
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq q.cast_nonneg,
          Real.sqrt_mul a.cast_nonneg]
      have h2 : Real.sqrt ((p ^ 2 * c : ℕ) : ℝ) = (p : ℝ) * Real.sqrt c := by
        push_cast
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq p.cast_nonneg]
      have h3 : (p : ℝ) * Real.sqrt c = (q : ℝ) * ((d : ℝ) * Real.sqrt c) := by
        rw [← hqd_eq_p, mul_assoc]
      have h4 : 2 * (Real.sqrt a * Real.sqrt b) + 2 * ((d : ℝ) * Real.sqrt c) =
          (d : ℝ) ^ 2 + c - a - b := by
        have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt a.cast_nonneg
        have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt b.cast_nonneg
        have hc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt c.cast_nonneg
        linear_combination hsq_id - ha2 - hb2 + hc2
      have h5 :
          (q : ℝ) * (Real.sqrt a * Real.sqrt b) + (q : ℝ) * ((d : ℝ) * Real.sqrt c) =
            (q : ℝ) * ((d : ℝ) ^ 2 + c - a - b) / 2 := by
        have h6 :
            2 * ((q : ℝ) * (Real.sqrt a * Real.sqrt b) +
              (q : ℝ) * ((d : ℝ) * Real.sqrt c)) =
              (q : ℝ) * (2 * (Real.sqrt a * Real.sqrt b) + 2 * ((d : ℝ) * Real.sqrt c)) := by
          ring
        rw [h4] at h6
        linarith
      rw [h1, h2, h3]
      push_cast
      exact h5.symm
    obtain ⟨_, k, hk⟩ := exists_sq_eq_of_sqrt_add_sqrt_mem_rat h_two_sum
    have hc_rat : Real.sqrt c ∈ Set.range (Rat.cast : ℚ → ℝ) := by
      refine ⟨(k : ℚ) / p, ?_⟩
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      have hk_real : (p : ℝ) ^ 2 * (c : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hk.symm
      push_cast
      refine (eq_div_of_mul_eq hp_ne ?_).symm
      calc
        Real.sqrt c * (p : ℝ) = Real.sqrt (p ^ 2) * Real.sqrt c := by
          rw [Real.sqrt_sq p.cast_nonneg, mul_comm]
        _ = Real.sqrt (p ^ 2 * c) := by
          rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (k ^ 2) := by rw [hk_real]
        _ = (k : ℝ) := Real.sqrt_sq k.cast_nonneg
    obtain ⟨rc, hrc⟩ := hc_rat
    have hab_rat : Real.sqrt a + Real.sqrt b ∈ Set.range (Rat.cast : ℚ → ℝ) :=
      ⟨d - rc, by push_cast; linarith [hd, hrc]⟩
    obtain ⟨ha_sq, hb_sq⟩ := exists_sq_eq_of_sqrt_add_sqrt_mem_rat hab_rat
    exact ⟨ha_sq, hb_sq, exists_sq_eq_of_sqrt_mem_rat ⟨rc, hrc⟩⟩

/-- Quadratic extension of an intermediate field `K ⊆ ℝ` by an element `α ∉ K` with `α ^ 2 ∈ K`,
represented explicitly as `{x + y * α | x ∈ K, y ∈ K}`. -/
private def adjQuad (K : IntermediateField ℚ ℝ) (α : ℝ)
    (hα2 : α ^ 2 ∈ K) (hα : α ∉ K) : IntermediateField K ℝ where
  carrier := {z : ℝ | ∃ x ∈ K, ∃ y ∈ K, z = x + y * α}
  zero_mem' := ⟨0, K.zero_mem, 0, K.zero_mem, by ring⟩
  one_mem' := ⟨1, K.one_mem, 0, K.zero_mem, by ring⟩
  add_mem' := by
    rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    exact ⟨x₁ + x₂, K.add_mem hx₁ hx₂, y₁ + y₂, K.add_mem hy₁ hy₂, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    refine ⟨x₁ * x₂ + y₁ * y₂ * α ^ 2,
      K.add_mem (K.mul_mem hx₁ hx₂) (K.mul_mem (K.mul_mem hy₁ hy₂) hα2),
      x₁ * y₂ + y₁ * x₂, K.add_mem (K.mul_mem hx₁ hy₂) (K.mul_mem hy₁ hx₂), ?_⟩
    ring
  algebraMap_mem' x := ⟨x, x.2, 0, K.zero_mem, by simp⟩
  inv_mem' := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    by_cases hz : x + y * α = 0
    · rw [hz, inv_zero]
      exact ⟨0, K.zero_mem, 0, K.zero_mem, by ring⟩
    · set Δ : ℝ := x ^ 2 - y ^ 2 * α ^ 2
      have hΔ_mem : Δ ∈ K := K.sub_mem (K.pow_mem hx 2) (K.mul_mem (K.pow_mem hy 2) hα2)
      have hΔ_ne : Δ ≠ 0 := by
        intro hΔ0
        by_cases hy0 : y = 0
        · have hx0 : x = 0 := by
            have hx2 : x ^ 2 = 0 := by simpa [Δ, hy0] using hΔ0
            exact sq_eq_zero_iff.mp hx2
          exact hz (by simp [hx0, hy0])
        · have hfac : (x / y - α) * (x / y + α) = 0 := by
            calc
              (x / y - α) * (x / y + α) = (x ^ 2 - y ^ 2 * α ^ 2) / y ^ 2 := by
                field_simp
                ring
              _ = Δ / y ^ 2 := rfl
              _ = 0 := by rw [hΔ0, zero_div]
          rcases mul_eq_zero.mp hfac with h1 | h1
          · exact hα (by convert K.div_mem hx hy using 1; linarith)
          · exact hα (by convert K.neg_mem (K.div_mem hx hy) using 1; linarith)
      refine ⟨x / Δ, K.div_mem hx hΔ_mem, -y / Δ, K.div_mem (K.neg_mem hy) hΔ_mem, ?_⟩
      refine inv_eq_of_mul_eq_one_right ?_
      calc
        (x + y * α) * (x / Δ + -y / Δ * α)
            = (x ^ 2 - y ^ 2 * α ^ 2) / Δ := by ring
        _ = Δ / Δ := rfl
        _ = 1 := div_self hΔ_ne

/-- Every element of `(IntermediateField.adjoin K {α}).restrictScalars ℚ` has the form
`x + y * α` with `x, y ∈ K` whenever `α ^ 2 ∈ K` and `α ∉ K`. -/
private lemma exists_add_mul_of_mem_adjoin_simple (K : IntermediateField ℚ ℝ)
    (α : ℝ) (hα2 : α ^ 2 ∈ K) (hα : α ∉ K) {z : ℝ}
    (hz : z ∈ (IntermediateField.adjoin K {α}).restrictScalars ℚ) :
    ∃ x ∈ K, ∃ y ∈ K, z = x + y * α := by
  have hle : IntermediateField.adjoin K {α} ≤ adjQuad K α hα2 hα := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact ⟨0, K.zero_mem, 1, K.one_mem, by ring⟩
  exact hle hz

/-- If `Real.sqrt b` lies in `K(Real.sqrt d)` with `Real.sqrt d ∉ K`, then `Real.sqrt b`
equals `x + y * Real.sqrt d` for some `x, y ∈ K` with `0 ≤ y`. -/
private lemma exists_add_nonneg_mul_sqrt_of_mem (K : IntermediateField ℚ ℝ)
    {d b : ℕ} (hd_not_mem : Real.sqrt d ∉ K)
    (hb_mem : Real.sqrt b ∈ (IntermediateField.adjoin K {Real.sqrt d}).restrictScalars ℚ) :
    ∃ x ∈ K, ∃ y ∈ K, 0 ≤ y ∧ Real.sqrt b = x + y * Real.sqrt d := by
  have hd2 : Real.sqrt d ^ 2 ∈ K := by
    rw [Real.sq_sqrt d.cast_nonneg]
    exact K.natCast_mem d
  obtain ⟨x, hx, y, hy, h_eq⟩ :=
    exists_add_mul_of_mem_adjoin_simple K (Real.sqrt d) hd2 hd_not_mem hb_mem
  have hsq : (b : ℝ) = (x ^ 2 + y ^ 2 * d) + (2 * x * y) * Real.sqrt d := by
    calc
      (b : ℝ) = Real.sqrt b ^ 2 := (Real.sq_sqrt b.cast_nonneg).symm
      _ = (x + y * Real.sqrt d) ^ 2 := by rw [h_eq]
      _ = (x ^ 2 + y ^ 2 * Real.sqrt d ^ 2) + (2 * x * y) * Real.sqrt d := by ring
      _ = (x ^ 2 + y ^ 2 * d) + (2 * x * y) * Real.sqrt d := by
        rw [Real.sq_sqrt d.cast_nonneg]
  have hxy : 2 * x * y = 0 := by
    by_contra hxy_ne
    have hsqrt_d : Real.sqrt d = ((b : ℝ) - (x ^ 2 + y ^ 2 * d)) / (2 * x * y) := by
      refine eq_div_of_mul_eq hxy_ne ?_
      linear_combination -hsq
    apply hd_not_mem
    rw [hsqrt_d]
    exact K.div_mem
      (K.sub_mem (K.natCast_mem b)
        (K.add_mem (K.pow_mem hx 2) (K.mul_mem (K.pow_mem hy 2) (K.natCast_mem d))))
      (K.mul_mem (K.mul_mem (K.natCast_mem 2) hx) hy)
  rcases mul_eq_zero.mp hxy with hx2 | hy0
  · have hx0 : x = 0 := (mul_eq_zero.mp hx2).resolve_left two_ne_zero
    have hy_nonneg : 0 ≤ y := by
      have hd_pos : 0 < Real.sqrt d := by
        refine Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ?_))
        rintro rfl
        exact hd_not_mem (by simp)
      by_contra hy_lt
      push Not at hy_lt
      have hprod_neg : y * Real.sqrt d < 0 := mul_neg_of_neg_of_pos hy_lt hd_pos
      linarith [Real.sqrt_nonneg b, h_eq]
    exact ⟨0, K.zero_mem, y, hy, hy_nonneg, by simpa [hx0] using h_eq⟩
  · exact ⟨x, hx, 0, K.zero_mem, le_rfl, by simpa [hy0] using h_eq⟩

/-- Inductive core over intermediate fields `K ⊆ ℝ` and finite sets `t : Finset ℕ`:
if `∑ b ∈ t, (w b : ℝ) * Real.sqrt b ∈ K` with `w b > 0` for all `b ∈ t`, then
`Real.sqrt b ∈ K` for all `b ∈ t`. -/
private theorem sqrt_mem_of_sum_rat_mul_sqrt_mem (w : ℕ → ℚ) :
    ∀ (n : ℕ) (K : IntermediateField ℚ ℝ) (t : Finset ℕ),
      t.card ≤ n →
      (∀ b ∈ t, 0 < w b) →
      (∑ b ∈ t, (w b : ℝ) * Real.sqrt b) ∈ K →
      ∀ b ∈ t, Real.sqrt b ∈ K := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K t ht_card hw hsum
    by_contra hnot
    push Not at hnot
    obtain ⟨d, hd_mem, hd_not_mem⟩ := hnot
    let L : IntermediateField ℚ ℝ :=
      (IntermediateField.adjoin K {Real.sqrt d}).restrictScalars ℚ
    have hKL : K ≤ L := fun x hx ↦
      IntermediateField.algebraMap_mem (IntermediateField.adjoin K {Real.sqrt d}) ⟨x, hx⟩
    have hd_L : Real.sqrt d ∈ L :=
      IntermediateField.mem_adjoin_simple_self K (Real.sqrt d)
    let t₁ : Finset ℕ := t.filter (fun b ↦ Real.sqrt b ∈ L)
    let t₂ : Finset ℕ := t.filter (fun b ↦ Real.sqrt b ∉ L)
    have ht₂_lt : t₂.card < t.card := by
      refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨d, hd_mem, ?_⟩)
      simp [hd_L]
    have hsum_split :
        (∑ b ∈ t, (w b : ℝ) * Real.sqrt b) =
          (∑ b ∈ t₁, (w b : ℝ) * Real.sqrt b) +
          (∑ b ∈ t₂, (w b : ℝ) * Real.sqrt b) :=
      (Finset.sum_filter_add_sum_filter_not t (fun b ↦ Real.sqrt b ∈ L)
        (fun b ↦ (w b : ℝ) * Real.sqrt b)).symm
    have hS₁_mem : (∑ b ∈ t₁, (w b : ℝ) * Real.sqrt b) ∈ L := by
      refine L.sum_mem fun b hb ↦ L.mul_mem ?_ (Finset.mem_filter.mp hb).2
      simp
    have hS₂_mem : (∑ b ∈ t₂, (w b : ℝ) * Real.sqrt b) ∈ L := by
      have hS_mem : (∑ b ∈ t, (w b : ℝ) * Real.sqrt b) ∈ L := hKL hsum
      have hsub :
          (∑ b ∈ t₂, (w b : ℝ) * Real.sqrt b) =
            (∑ b ∈ t, (w b : ℝ) * Real.sqrt b) -
            (∑ b ∈ t₁, (w b : ℝ) * Real.sqrt b) := by
        linarith [hsum_split]
      rw [hsub]
      exact L.sub_mem hS_mem hS₁_mem
    have ht₂_all : ∀ b ∈ t₂, Real.sqrt b ∈ L :=
      ih t₂.card (ht₂_lt.trans_le ht_card) L t₂ le_rfl
        (fun b hb ↦ hw b (Finset.mem_filter.mp hb).1) hS₂_mem
    have ht_all_L : ∀ b ∈ t, Real.sqrt b ∈ L := by
      intro b hb
      by_cases hbL : Real.sqrt b ∈ L
      · exact hbL
      · exact ht₂_all b (Finset.mem_filter.mpr ⟨hb, hbL⟩)
    choose x hx_mem y hy_mem h_prop using
      fun b (hb : b ∈ t) ↦ exists_add_nonneg_mul_sqrt_of_mem K hd_not_mem (ht_all_L b hb)
    have hy_d_pos : 0 < y d hd_mem := by
      refine lt_of_le_of_ne (h_prop d hd_mem).1 ?_
      intro hyd0
      have hsqrt_d : Real.sqrt d = x d hd_mem := by
        have h_eq := (h_prop d hd_mem).2
        rw [← hyd0, zero_mul, add_zero] at h_eq
        exact h_eq
      exact hd_not_mem (hsqrt_d ▸ hx_mem d hd_mem)
    let A : ℝ := ∑ b ∈ t.attach, (w b.1 : ℝ) * x b.1 b.2
    let B : ℝ := ∑ b ∈ t.attach, (w b.1 : ℝ) * y b.1 b.2
    have hA_mem : A ∈ K := by
      refine K.sum_mem fun b _ ↦ K.mul_mem ?_ (hx_mem b.1 b.2)
      simp
    have hB_mem : B ∈ K := by
      refine K.sum_mem fun b _ ↦ K.mul_mem ?_ (hy_mem b.1 b.2)
      simp
    have hB_pos : 0 < B := by
      refine Finset.sum_pos' ?_ ⟨⟨d, hd_mem⟩, Finset.mem_attach t ⟨d, hd_mem⟩, ?_⟩
      · intro b _
        have hwb : 0 < (w b.1 : ℝ) := Rat.cast_pos.mpr (hw b.1 b.2)
        exact mul_nonneg hwb.le (h_prop b.1 b.2).1
      · have hwd : 0 < (w d : ℝ) := Rat.cast_pos.mpr (hw d hd_mem)
        exact mul_pos hwd hy_d_pos
    have hsum_AB : (∑ b ∈ t, (w b : ℝ) * Real.sqrt b) = A + B * Real.sqrt d := by
      rw [← Finset.sum_attach t (fun b ↦ (w b : ℝ) * Real.sqrt b)]
      calc
        (∑ b ∈ t.attach, (w b.1 : ℝ) * Real.sqrt b.1)
            = ∑ b ∈ t.attach, (w b.1 : ℝ) * (x b.1 b.2 + y b.1 b.2 * Real.sqrt d) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [(h_prop b.1 b.2).2]
        _ = (∑ b ∈ t.attach, (w b.1 : ℝ) * x b.1 b.2) +
            (∑ b ∈ t.attach, (w b.1 : ℝ) * y b.1 b.2) * Real.sqrt d := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    have hsqrt_d_K : Real.sqrt d ∈ K := by
      have hB_sqrt : B * Real.sqrt d ∈ K := by
        have heq : B * Real.sqrt d = (∑ b ∈ t, (w b : ℝ) * Real.sqrt b) - A := by
          linarith [hsum_AB]
        rw [heq]
        exact K.sub_mem hsum hA_mem
      have heq2 : Real.sqrt d = (B * Real.sqrt d) / B := by
        field_simp [hB_pos.ne']
      rw [heq2]
      exact K.div_mem hB_sqrt hB_mem
    exact hd_not_mem hsqrt_d_K

/-- If a finite sum of square roots of natural numbers with positive rational coefficients is
rational, then every radicand is the square of a natural number. -/
theorem exists_sq_eq_of_sum_rat_mul_sqrt_mem_rat {ι : Type*} (s : Finset ι) (c : ι → ℚ)
    (a : ι → ℕ) (hc : ∀ i ∈ s, 0 < c i)
    (h : (∑ i ∈ s, (c i : ℝ) * Real.sqrt (a i)) ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∀ i ∈ s, ∃ k : ℕ, k ^ 2 = a i := by
  classical
  let t : Finset ℕ := s.image a
  let w : ℕ → ℚ := fun b ↦ ∑ i ∈ s.filter (fun i ↦ a i = b), c i
  have hw : ∀ b ∈ t, 0 < w b := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.sum_pos
      (fun j hj ↦ hc j (Finset.mem_filter.mp hj).1)
      ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have hsum_eq :
      (∑ b ∈ t, (w b : ℝ) * Real.sqrt b) = ∑ i ∈ s, (c i : ℝ) * Real.sqrt (a i) := by
    calc
      (∑ b ∈ t, (w b : ℝ) * Real.sqrt b)
          = ∑ b ∈ t, ∑ i ∈ s.filter (fun i ↦ a i = b), (c i : ℝ) * Real.sqrt (a i) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Rat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i ∈ s, (c i : ℝ) * Real.sqrt (a i) :=
        Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem a hi)
          (fun i ↦ (c i : ℝ) * Real.sqrt (a i))
  have hsum_bot : (∑ b ∈ t, (w b : ℝ) * Real.sqrt b) ∈ (⊥ : IntermediateField ℚ ℝ) := by
    obtain ⟨q, hq⟩ := h
    rw [hsum_eq, ← hq]
    simp
  have hall_bot := sqrt_mem_of_sum_rat_mul_sqrt_mem w t.card ⊥ t le_rfl hw hsum_bot
  intro i hi
  have hai_bot : Real.sqrt (a i) ∈ (⊥ : IntermediateField ℚ ℝ) :=
    hall_bot (a i) (Finset.mem_image_of_mem a hi)
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hai_bot
  exact exists_sq_eq_of_sqrt_mem_rat ⟨q, by simpa using hq⟩

/-- If a finite sum of square roots of natural numbers with positive rational coefficients is
rational, then every square root equals a natural number. -/
theorem exists_natCast_eq_sqrt_of_sum_rat_mul_sqrt_mem_rat {ι : Type*} (s : Finset ι)
    (c : ι → ℚ) (a : ι → ℕ) (hc : ∀ i ∈ s, 0 < c i)
    (h : (∑ i ∈ s, (c i : ℝ) * Real.sqrt (a i)) ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∀ i ∈ s, ∃ k : ℕ, Real.sqrt (a i) = k := by
  intro i hi
  obtain ⟨k, hk⟩ := exists_sq_eq_of_sum_rat_mul_sqrt_mem_rat s c a hc h i hi
  exact ⟨k, by rw [← hk, Nat.cast_pow, Real.sqrt_sq k.cast_nonneg]⟩

end Papers.arxiv_2503_20458
