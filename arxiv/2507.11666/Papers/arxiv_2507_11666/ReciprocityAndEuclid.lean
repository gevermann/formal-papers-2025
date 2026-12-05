module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "On a family of sums of
   powers of the floor function and their links with generalized Dedekind sums",
   arXiv:2507.11666v1, https://arxiv.org/abs/2507.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11666.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_11666.LowPowers
import Papers.arxiv_2507_11666.ModProductSum

/-!
# Reciprocity Laws, Euclidean Remainder Formulas, and Classical Dedekind Sums

This module formalizes Sections 3.3 and 4 of Steven Brown, *"On a family of sums of powers of the
floor function and their links with generalized Dedekind sums"* (`arXiv:2507.11666v1`), proved in
standard Lean axioms.

Combining the coprime identities for $\mathbf{S}_2(b, a)$, $\mathbf{S}_3(b, a)$, and
$\mathbf{W}_b(a)$ from `Papers.arxiv_2507_11666.LowPowers` and
`Papers.arxiv_2507_11666.ModProductSum`, we first prove the reciprocity laws for $\mathbf{S}_2$,
$\mathbf{W}$, and $\mathbf{S}_3$. Using the reciprocity law for $\mathbf{W}$ together with
modular reduction of $\mathbf{W}_b(a)$, we derive the one-step Euclidean recursion for
$\mathbf{W}_a(b)$, establish the monotonicity, coprimality, and unique-termination properties of
the Euclidean remainder sequence $(u_i)_{i \ge 0}$, compound the $N$-step telescoping sum, and
obtain the closed-form alternating formula for $\mathbf{W}_a(b)$ in terms of consecutive Euclidean
remainders. Finally, we relate $\mathbf{W}_a(b)$ to the classical Dedekind sum $s(b, a)$, deduce
Dedekind's reciprocity law, derive closed-form Euclidean formulas for $s(b, a)$ under both
initializations $(u_0, u_1) = (a, b)$ and $(u_0, u_1) = (b, a)$, and verify concrete multi-step
and non-coprime benchmark evaluations.

## Main declarations

- `Papers.arxiv_2507_11666.floorPowerSum_two_reciprocity_mul`,
  `Papers.arxiv_2507_11666.floorPowerSum_two_reciprocity`,
  `Papers.arxiv_2507_11666.wSum_reciprocity_mul`,
  `Papers.arxiv_2507_11666.wSum_reciprocity`,
  `Papers.arxiv_2507_11666.floorPowerSum_three_reciprocity_mul`,
  `Papers.arxiv_2507_11666.floorPowerSum_three_reciprocity`:
  cleared-denominator and real reciprocity laws for $\mathbf{S}_2$, $\mathbf{W}$, and
  $\mathbf{S}_3$.
- `Papers.arxiv_2507_11666.wSum_induction_step`,
  `Papers.arxiv_2507_11666.euclidSeq_euclidLen_eq_one`,
  `Papers.arxiv_2507_11666.existsUnique_euclidSeq_eq_one`,
  `Papers.arxiv_2507_11666.wSum_euclidSeq_compounded`,
  `Papers.arxiv_2507_11666.wSum_eq_euclidSeq_sum`:
  one-step Euclidean reduction, structural properties of `euclidSeq` and `euclidLen`, compounded
  $N$-step identity, and closed-form Euclidean formula for $\mathbf{W}_a(b)$.
- `Papers.arxiv_2507_11666.dedekindSum_eq_wSum_sub`,
  `Papers.arxiv_2507_11666.wSum_eq_dedekindSum`,
  `Papers.arxiv_2507_11666.dedekindSum_reciprocity`,
  `Papers.arxiv_2507_11666.dedekindSum_eq_euclidSeq_sum`,
  `Papers.arxiv_2507_11666.dedekindSum_eq_euclidSeq_sum_swap`:
  algebraic bridge between $\mathbf{W}_a(b)$ and $s(b, a)$, Dedekind's reciprocity law, and
  closed-form Euclidean formulas for $s(b, a)$.
- `Papers.arxiv_2507_11666.coprime_five_seven_benchmark`,
  `Papers.arxiv_2507_11666.noncoprime_twelve_eight_benchmark`:
  intended-domain concrete benchmarks on $(a, b) = (5, 7)$ and $(n, m) = (12, 8)$.

## Source correspondence

- `submissionArxiv20250715.tex`:
  - Section 4 (`thm:reciprocity_S2`, `eq:reciprocity_S2`, `thm:reciprocity_W`, `eq:reciprocity_W`,
    `thm:reciprocity_S3`, `eq:reciprocity_S3`, lines 464–496):
    `floorPowerSum_two_reciprocity_mul`, `floorPowerSum_two_reciprocity`, `wSum_reciprocity_mul`,
    `wSum_reciprocity`, `floorPowerSum_three_reciprocity_mul`, `floorPowerSum_three_reciprocity`.
  - Section 3.3 (`eq:induction_W`, `eq:Wab_fn_ui`, lines 436–463):
    `wSum_induction_step`, `euclidLen_pos`, `euclidSeq_euclidLen_eq_one`,
    `euclidSeq_eq_zero_of_gt_euclidLen`, `euclidSeq_pos_of_le_euclidLen`, `euclidSeq_coprime_succ`,
    `euclidSeq_strictAntiOn`, `euclidLen_eq_of_euclidSeq_eq_one`, `existsUnique_euclidSeq_eq_one`,
    `wSum_euclidSeq_compounded`, `wSum_eq_euclidSeq_sum`, `wSum_eq_euclidSeq_sum_of_lt`,
    `wSum_eq_euclidSeq_sum_of_eq_one`.
  - Section 4.1 (`eq:rel_Wab_sba`, lines 498–528) and Section 4.2 (lines 529–538):
    `dedekindSum_eq_wSum_sub`, `wSum_eq_dedekindSum`, `dedekindSum_reciprocity`,
    `dedekindSum_eq_euclidSeq_sum`, `dedekindSum_eq_euclidSeq_sum_swap`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_11666

/-! ### Reciprocity laws for $\mathbf{S}_2$, $\mathbf{W}$, and $\mathbf{S}_3$ -/

/-- Cleared-denominator reciprocity law for the quadratic floor-power sum $\mathbf{S}_2$: for
positive coprime integers $a$ and $b$,
$6\bigl(a\,\mathbf{S}_2(a, b) + b\,\mathbf{S}_2(b, a)\bigr) = (a - 1)(2 a - 1)(b - 1)(2 b - 1)$. -/
theorem floorPowerSum_two_reciprocity_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    6 * ((a : ℤ) * floorPowerSum 2 a b + (b : ℤ) * floorPowerSum 2 b a) =
      ((a : ℤ) - 1) * (2 * (a : ℤ) - 1) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) := by
  have hbZ_ne : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hS2 := floorPowerSum_two_coprime_mul ha hb hab
  have hW := wSum_coprime_eq_floorPowerSum_two_mul ha hb hab
  have hmul :
      (b : ℤ) * (6 * ((a : ℤ) * floorPowerSum 2 a b + (b : ℤ) * floorPowerSum 2 b a)) =
        (b : ℤ) * (((a : ℤ) - 1) * (2 * (a : ℤ) - 1) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1)) := by
    calc
      (b : ℤ) * (6 * ((a : ℤ) * floorPowerSum 2 a b + (b : ℤ) * floorPowerSum 2 b a))
        = (a : ℤ) * (6 * (b : ℤ) * floorPowerSum 2 a b) +
            6 * (b : ℤ) ^ 2 * floorPowerSum 2 b a := by ring
      _ = (a : ℤ) * (12 * wSum b a -
            (b : ℤ) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) * (3 - (a : ℤ))) +
          ((b : ℤ) * (1 + (a : ℤ) ^ 2) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) -
            12 * (a : ℤ) * wSum b a) := by
        rw [show 6 * (b : ℤ) * floorPowerSum 2 a b =
          12 * wSum b a - (b : ℤ) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) * (3 - (a : ℤ)) by linarith,
          hS2]
      _ = (b : ℤ) * (((a : ℤ) - 1) * (2 * (a : ℤ) - 1) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1)) := by
        ring
  exact mul_left_cancel₀ hbZ_ne hmul

/-- Real reciprocity law for the quadratic floor-power sum $\mathbf{S}_2$: for positive coprime
integers $a$ and $b$,
$a\,\mathbf{S}_2(a, b) + b\,\mathbf{S}_2(b, a) = \frac{1}{6}(a - 1)(2 a - 1)(b - 1)(2 b - 1)$. -/
theorem floorPowerSum_two_reciprocity {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (a : ℝ) * (floorPowerSum 2 a b : ℝ) + (b : ℝ) * (floorPowerSum 2 b a : ℝ) =
      (1 / 6 : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) * ((b : ℝ) - 1) * (2 * (b : ℝ) - 1) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (floorPowerSum_two_reciprocity_mul ha hb hab)
  push_cast at h; linarith

/-- Cleared-denominator reciprocity law for the modular remainder sum $\mathbf{W}$: for positive
coprime integers $a$ and $b$,
$12\bigl(a^2 \mathbf{W}_b(a) + b^2 \mathbf{W}_a(b)\bigr) =
a b \bigl((1 + a^2)(1 + b^2) - a b (a - 3)(b - 3)\bigr)$. -/
theorem wSum_reciprocity_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    12 * ((a : ℤ) ^ 2 * wSum b a + (b : ℤ) ^ 2 * wSum a b) =
      (a : ℤ) * (b : ℤ) *
        ((1 + (a : ℤ) ^ 2) * (1 + (b : ℤ) ^ 2) -
          (a : ℤ) * (b : ℤ) * ((a : ℤ) - 3) * ((b : ℤ) - 3)) := by
  have hS2 := floorPowerSum_two_coprime_mul hb ha hab.symm
  have hW := wSum_coprime_eq_floorPowerSum_two_mul ha hb hab
  calc
    12 * ((a : ℤ) ^ 2 * wSum b a + (b : ℤ) ^ 2 * wSum a b)
      = (a : ℤ) ^ 2 * (12 * wSum b a) + 12 * (b : ℤ) ^ 2 * wSum a b := by ring
    _ = (b : ℤ) * (6 * (a : ℤ) ^ 2 * floorPowerSum 2 a b) +
          (a : ℤ) ^ 2 * (b : ℤ) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) * (3 - (a : ℤ)) +
          12 * (b : ℤ) ^ 2 * wSum a b := by
        rw [hW]; ring
    _ = (b : ℤ) * ((a : ℤ) * (1 + (b : ℤ) ^ 2) * ((a : ℤ) - 1) * (2 * (a : ℤ) - 1) -
            12 * (b : ℤ) * wSum a b) +
          (a : ℤ) ^ 2 * (b : ℤ) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) * (3 - (a : ℤ)) +
          12 * (b : ℤ) ^ 2 * wSum a b := by
        rw [hS2]
    _ = (a : ℤ) * (b : ℤ) *
          ((1 + (a : ℤ) ^ 2) * (1 + (b : ℤ) ^ 2) -
            (a : ℤ) * (b : ℤ) * ((a : ℤ) - 3) * ((b : ℤ) - 3)) := by
        ring

/-- Real reciprocity law for the modular remainder sum $\mathbf{W}$: for positive coprime integers
$a$ and $b$,
$a^2 \mathbf{W}_b(a) + b^2 \mathbf{W}_a(b) =
\frac{a b}{12}\bigl((1 + a^2)(1 + b^2) - a b (a - 3)(b - 3)\bigr)$. -/
theorem wSum_reciprocity {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (a : ℝ) ^ 2 * (wSum b a : ℝ) + (b : ℝ) ^ 2 * (wSum a b : ℝ) =
      ((a : ℝ) * (b : ℝ) / 12) *
        ((1 + (a : ℝ) ^ 2) * (1 + (b : ℝ) ^ 2) -
          (a : ℝ) * (b : ℝ) * ((a : ℝ) - 3) * ((b : ℝ) - 3)) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (wSum_reciprocity_mul ha hb hab)
  push_cast at h; linarith

/-- Cleared-denominator reciprocity law for the cubic floor-power sum $\mathbf{S}_3$: for positive
coprime integers $a$ and $b$,
$4\bigl(a(a - 1)\mathbf{S}_3(a, b) + b(b - 1)\mathbf{S}_3(b, a)\bigr) =
(a - 1)^2 (b - 1)^2 \bigl((a - 1)(b - 1) + a b\bigr)$. -/
theorem floorPowerSum_three_reciprocity_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    4 * ((a : ℤ) * ((a : ℤ) - 1) * floorPowerSum 3 a b +
        (b : ℤ) * ((b : ℤ) - 1) * floorPowerSum 3 b a) =
      ((a : ℤ) - 1) ^ 2 * ((b : ℤ) - 1) ^ 2 *
        (((a : ℤ) - 1) * ((b : ℤ) - 1) + (a : ℤ) * (b : ℤ)) := by
  have hlin_ab := floorPowerSum_three_coprime_linear_rel hb ha hab.symm
  have hlin_ba := floorPowerSum_three_coprime_linear_rel ha hb hab
  have h4_ab : 4 * floorPowerSum 3 a b =
      2 * ((b : ℤ) - 1) ^ 3 * floorPowerSum 0 a b -
      3 * ((b : ℤ) - 1) ^ 2 * (2 * floorPowerSum 1 a b) +
      6 * ((b : ℤ) - 1) * floorPowerSum 2 a b := by linarith
  have h4_ba : 4 * floorPowerSum 3 b a =
      2 * ((a : ℤ) - 1) ^ 3 * floorPowerSum 0 b a -
      3 * ((a : ℤ) - 1) ^ 2 * (2 * floorPowerSum 1 b a) +
      6 * ((a : ℤ) - 1) * floorPowerSum 2 b a := by linarith
  rw [floorPowerSum_zero_eq ha b, floorPowerSum_one_coprime_mul hb ha hab.symm] at h4_ab
  rw [floorPowerSum_zero_eq hb a, floorPowerSum_one_coprime_mul ha hb hab] at h4_ba
  have hrec2 := floorPowerSum_two_reciprocity_mul ha hb hab
  calc
    4 * ((a : ℤ) * ((a : ℤ) - 1) * floorPowerSum 3 a b +
        (b : ℤ) * ((b : ℤ) - 1) * floorPowerSum 3 b a)
      = (a : ℤ) * ((a : ℤ) - 1) * (4 * floorPowerSum 3 a b) +
          (b : ℤ) * ((b : ℤ) - 1) * (4 * floorPowerSum 3 b a) := by ring
    _ = (a : ℤ) * ((a : ℤ) - 1) *
          (2 * ((b : ℤ) - 1) ^ 3 * ((a : ℤ) - 1) -
            3 * ((b : ℤ) - 1) ^ 2 * (((b : ℤ) - 1) * ((a : ℤ) - 1)) +
            6 * ((b : ℤ) - 1) * floorPowerSum 2 a b) +
        (b : ℤ) * ((b : ℤ) - 1) *
          (2 * ((a : ℤ) - 1) ^ 3 * ((b : ℤ) - 1) -
            3 * ((a : ℤ) - 1) ^ 2 * (((a : ℤ) - 1) * ((b : ℤ) - 1)) +
            6 * ((a : ℤ) - 1) * floorPowerSum 2 b a) := by
        rw [h4_ab, h4_ba]
    _ = -((a : ℤ) - 1) ^ 2 * ((b : ℤ) - 1) ^ 3 * (a : ℤ) -
          ((a : ℤ) - 1) ^ 3 * ((b : ℤ) - 1) ^ 2 * (b : ℤ) +
          ((a : ℤ) - 1) * ((b : ℤ) - 1) *
            (6 * ((a : ℤ) * floorPowerSum 2 a b + (b : ℤ) * floorPowerSum 2 b a)) := by
        ring
    _ = ((a : ℤ) - 1) ^ 2 * ((b : ℤ) - 1) ^ 2 *
          (((a : ℤ) - 1) * ((b : ℤ) - 1) + (a : ℤ) * (b : ℤ)) := by
        rw [hrec2]; ring

/-- Real reciprocity law for the cubic floor-power sum $\mathbf{S}_3$: for positive coprime
integers $a$ and $b$,
$a(a - 1)\mathbf{S}_3(a, b) + b(b - 1)\mathbf{S}_3(b, a) =
\frac{1}{4}(a - 1)^2 (b - 1)^2 \bigl((a - 1)(b - 1) + a b\bigr)$. -/
theorem floorPowerSum_three_reciprocity {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (a : ℝ) * ((a : ℝ) - 1) * (floorPowerSum 3 a b : ℝ) +
        (b : ℝ) * ((b : ℝ) - 1) * (floorPowerSum 3 b a : ℝ) =
      (1 / 4 : ℝ) * ((a : ℝ) - 1) ^ 2 * ((b : ℝ) - 1) ^ 2 *
        (((a : ℝ) - 1) * ((b : ℝ) - 1) + (a : ℝ) * (b : ℝ)) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (floorPowerSum_three_reciprocity_mul ha hb hab)
  push_cast at h; linarith

/-! ### Euclidean remainder sequence and closed-form formula for $\mathbf{W}_a(b)$ -/

private lemma natCast_mod_eq_int_emod (a b : ℕ) :
    ((a % b : ℕ) : ℤ) = (a : ℤ) % (b : ℤ) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hdiv : (b : ℤ) * ((a / b : ℕ) : ℤ) + ((a % b : ℕ) : ℤ) = (a : ℤ) :=
      by exact_mod_cast Nat.div_add_mod a b
    rw [← hdiv, add_comm, Int.add_mul_emod_self_left]
    exact (Int.emod_eq_of_lt (Nat.cast_nonneg _)
      (Nat.cast_lt.mpr (Nat.mod_lt a (Nat.pos_of_ne_zero hb)))).symm

/-- One-step Euclidean reduction formula for $\mathbf{W}_a(b)$: for positive coprime integers
$a$ and $b$, $\mathbf{W}_a(b) = f(a, b) - (a / b)^2 \mathbf{W}_b(a \bmod b)$. -/
theorem wSum_induction_step {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (wSum a b : ℝ) = euclidAuxF a b - ((a : ℝ) / (b : ℝ)) ^ 2 * (wSum b ((a % b : ℕ) : ℤ) : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hrec := wSum_reciprocity ha hb hab
  have hmod : wSum b (a : ℤ) = wSum b ((a % b : ℕ) : ℤ) := by
    rw [wSum_mod, natCast_mod_eq_int_emod]
  rw [hmod] at hrec
  rw [euclidAuxF_def]
  field_simp [hbR] at hrec ⊢
  linarith

/-- Whenever $0 < b$, the Euclidean stopping index `euclidLen a b` is at least $1$. -/
theorem euclidLen_pos {a b : ℕ} (hb : 0 < b) : 1 ≤ euclidLen a b := by
  rw [euclidLen_def]
  have hb0 : b ≠ 0 := hb.ne'
  split_ifs <;> omega

private lemma coprime_mod_step {a b : ℕ} (hab : Nat.Coprime a b) : Nat.Coprime b (a % b) := by
  rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec b a]
  exact hab.symm.gcd_eq_one

private lemma coprime_mod_pos {a b : ℕ} (hb : 1 < b) (hab : Nat.Coprime a b) : 0 < a % b := by
  by_contra h0
  have hdvd : b ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
  have h1 : b ∣ 1 := by
    rw [← hab.gcd_eq_one]
    exact Nat.dvd_gcd hdvd (dvd_refl b)
  exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)

/-- For positive coprime integers $a$ and $b$, the Euclidean remainder sequence reaches $1$ at
index $N = \mathrm{euclidLen}(a, b)$. -/
theorem euclidSeq_euclidLen_eq_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) : euclidSeq a b (euclidLen a b) = 1 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases eq_or_lt_of_le (show 1 ≤ b by omega) with rfl | hb1
    · simp
    · have hmod_lt : a % b < b := Nat.mod_lt a hb
      have hcop' : Nat.Coprime b (a % b) := coprime_mod_step hab
      have hmod_pos : 0 < a % b := coprime_mod_pos hb1 hab
      rw [euclidLen_of_gt_one a hb1, add_comm 1, euclidSeq_succ_eq hb]
      exact ih (a % b) hmod_lt hb hmod_pos hcop'

/-- For positive coprime integers $a$ and $b$, all terms of `euclidSeq a b` strictly beyond
`euclidLen a b` vanish. -/
theorem euclidSeq_eq_zero_of_gt_euclidLen {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) {i : ℕ} (hi : euclidLen a b < i) : euclidSeq a b i = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, i = euclidLen a b + 1 + d := ⟨i - (euclidLen a b + 1), by omega⟩
  clear hi
  have hlen_pos : 1 ≤ euclidLen a b := euclidLen_pos hb
  have hN1 : euclidSeq a b (euclidLen a b + 1) = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, euclidLen a b = m + 1 := ⟨euclidLen a b - 1, by omega⟩
    have hu_one : euclidSeq a b (m + 1) = 1 := hm ▸ euclidSeq_euclidLen_eq_one ha hb hab
    rw [hm, show m + 1 + 1 = m + 2 by ring, euclidSeq_add_two, hu_one]
    simp [Nat.mod_one]
  induction d with
  | zero => simpa using hN1
  | succ d ih =>
    obtain ⟨k, hk⟩ : ∃ k, euclidLen a b + 1 + d = k + 1 := ⟨euclidLen a b + d, by omega⟩
    rw [show euclidLen a b + 1 + (d + 1) = k + 2 by omega, euclidSeq_add_two, ← hk, ih]
    simp

/-- For positive coprime integers $a$ and $b$, every term `euclidSeq a b i` up to `euclidLen a b`
is strictly positive. -/
theorem euclidSeq_pos_of_le_euclidLen {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) {i : ℕ} (hi : i ≤ euclidLen a b) : 0 < euclidSeq a b i := by
  induction b using Nat.strong_induction_on generalizing a i with
  | ind b ih =>
    rcases i with _ | i
    · simpa using ha
    · rcases eq_or_lt_of_le (show 1 ≤ b by omega) with rfl | hb1
      · simp only [euclidLen_one] at hi
        obtain rfl : i = 0 := by omega
        simp
      · rw [euclidLen_of_gt_one a hb1] at hi
        have hi' : i ≤ euclidLen b (a % b) := by omega
        have hmod_lt : a % b < b := Nat.mod_lt a hb
        have hcop' : Nat.Coprime b (a % b) := coprime_mod_step hab
        have hmod_pos : 0 < a % b := coprime_mod_pos hb1 hab
        rw [euclidSeq_succ_eq hb]
        exact ih (a % b) hmod_lt hb hmod_pos hcop' hi'

/-- For positive coprime integers $a$ and $b$, consecutive remainders $u_i$ and $u_{i+1}$ remain
coprime for every $0 \le i < \mathrm{euclidLen}(a, b)$. -/
theorem euclidSeq_coprime_succ {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) {i : ℕ} (hi : i < euclidLen a b) :
    Nat.Coprime (euclidSeq a b i) (euclidSeq a b (i + 1)) := by
  induction b using Nat.strong_induction_on generalizing a i with
  | ind b ih =>
    rcases i with _ | i
    · simpa using hab
    · rcases eq_or_lt_of_le (show 1 ≤ b by omega) with rfl | hb1
      · simp at hi
      · rw [euclidLen_of_gt_one a hb1] at hi
        have hi' : i < euclidLen b (a % b) := by omega
        have hmod_lt : a % b < b := Nat.mod_lt a hb
        have hcop' : Nat.Coprime b (a % b) := coprime_mod_step hab
        have hmod_pos : 0 < a % b := coprime_mod_pos hb1 hab
        rw [euclidSeq_succ_eq hb i, euclidSeq_succ_eq hb (i + 1)]
        exact ih (a % b) hmod_lt hb hmod_pos hcop' hi'

/-- For positive coprime integers $a$ and $b$, the Euclidean remainder sequence satisfies
$u_{i+1} < u_i$ for every $1 \le i \le \mathrm{euclidLen}(a, b)$. -/
theorem euclidSeq_strictAntiOn {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ euclidLen a b) :
    euclidSeq a b (i + 1) < euclidSeq a b i := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have hpos : 0 < euclidSeq a b (m + 1) := euclidSeq_pos_of_le_euclidLen ha hb hab hiN
  rw [show m + 1 + 1 = m + 2 by ring, euclidSeq_add_two_of_pos hpos]
  exact Nat.mod_lt _ hpos

/-- Characterization of `euclidLen a b` as the unique index $N \ge 1$ at which `euclidSeq a b N`
equals $1$. -/
theorem euclidLen_eq_of_euclidSeq_eq_one {a b N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (hN1 : 1 ≤ N) (hN : euclidSeq a b N = 1) : N = euclidLen a b := by
  rcases lt_trichotomy N (euclidLen a b) with hlt | heq | hgt
  · have hanti := euclidSeq_strictAntiOn ha hb hab hN1 hlt.le
    have hpos := euclidSeq_pos_of_le_euclidLen ha hb hab (show N + 1 ≤ euclidLen a b by omega)
    omega
  · exact heq
  · have hzero := euclidSeq_eq_zero_of_gt_euclidLen ha hb hab hgt
    omega

/-- For positive coprime integers $a$ and $b$, there exists a unique index $N \ge 1$ such that
$u_N = 1$. -/
theorem existsUnique_euclidSeq_eq_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) : ∃! N : ℕ, 1 ≤ N ∧ euclidSeq a b N = 1 := by
  refine ⟨euclidLen a b, ⟨euclidLen_pos hb, euclidSeq_euclidLen_eq_one ha hb hab⟩, ?_⟩
  rintro N ⟨hN1, hN⟩
  exact euclidLen_eq_of_euclidSeq_eq_one ha hb hab hN1 hN

private lemma wSum_euclidSeq_telescope {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) {m : ℕ} (hm : m ≤ euclidLen a b) :
    (wSum (euclidSeq a b 0) (euclidSeq a b 1) : ℝ) =
      (∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * ((euclidSeq a b 0 : ℝ) / (euclidSeq a b k : ℝ)) ^ 2 *
          euclidAuxF (euclidSeq a b k) (euclidSeq a b (k + 1))) +
      (-1 : ℝ) ^ m * ((euclidSeq a b 0 : ℝ) / (euclidSeq a b m : ℝ)) ^ 2 *
        (wSum (euclidSeq a b m) (euclidSeq a b (m + 1)) : ℝ) := by
  induction m with
  | zero =>
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    simp [haR]
  | succ m ih =>
    have hm_lt : m < euclidLen a b := Nat.lt_of_succ_le hm
    have hm_le : m ≤ euclidLen a b := hm_lt.le
    rw [ih hm_le, Finset.sum_range_succ]
    have hum_pos : 0 < euclidSeq a b m := euclidSeq_pos_of_le_euclidLen ha hb hab hm_le
    have hum1_pos : 0 < euclidSeq a b (m + 1) := euclidSeq_pos_of_le_euclidLen ha hb hab hm
    have hum_cop : Nat.Coprime (euclidSeq a b m) (euclidSeq a b (m + 1)) :=
      euclidSeq_coprime_succ ha hb hab hm_lt
    have hstep := wSum_induction_step hum_pos hum1_pos hum_cop
    rw [← euclidSeq_add_two_of_pos hum1_pos] at hstep
    have humR : (euclidSeq a b m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hum_pos.ne'
    have hum1R : (euclidSeq a b (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hum1_pos.ne'
    rw [hstep, pow_succ (-1 : ℝ)]
    have hmul_sq :
        ((euclidSeq a b 0 : ℝ) / (euclidSeq a b m : ℝ)) ^ 2 *
          ((euclidSeq a b m : ℝ) / (euclidSeq a b (m + 1) : ℝ)) ^ 2 =
        ((euclidSeq a b 0 : ℝ) / (euclidSeq a b (m + 1) : ℝ)) ^ 2 := by
      field_simp [humR, hum1R]
    calc
      (∑ x ∈ Finset.range m,
          (-1 : ℝ) ^ x * ((euclidSeq a b 0 : ℝ) / (euclidSeq a b x : ℝ)) ^ 2 *
            euclidAuxF (euclidSeq a b x) (euclidSeq a b (x + 1))) +
        (-1 : ℝ) ^ m * ((euclidSeq a b 0 : ℝ) / (euclidSeq a b m : ℝ)) ^ 2 *
          (euclidAuxF (euclidSeq a b m) (euclidSeq a b (m + 1)) -
            ((euclidSeq a b m : ℝ) / (euclidSeq a b (m + 1) : ℝ)) ^ 2 *
              (wSum (euclidSeq a b (m + 1)) (euclidSeq a b (m + 2)) : ℝ))
        = (∑ x ∈ Finset.range m,
            (-1 : ℝ) ^ x * ((euclidSeq a b 0 : ℝ) / (euclidSeq a b x : ℝ)) ^ 2 *
              euclidAuxF (euclidSeq a b x) (euclidSeq a b (x + 1))) +
          (-1 : ℝ) ^ m * ((euclidSeq a b 0 : ℝ) / (euclidSeq a b m : ℝ)) ^ 2 *
            euclidAuxF (euclidSeq a b m) (euclidSeq a b (m + 1)) +
          ((-1 : ℝ) ^ m * (-1 : ℝ)) *
            (((euclidSeq a b 0 : ℝ) / (euclidSeq a b m : ℝ)) ^ 2 *
              ((euclidSeq a b m : ℝ) / (euclidSeq a b (m + 1) : ℝ)) ^ 2) *
            (wSum (euclidSeq a b (m + 1)) (euclidSeq a b (m + 1 + 1)) : ℝ) := by ring
      _ = _ := by rw [hmul_sq]

/-- Compounded $N$-step Euclidean recursion for $\mathbf{W}_{u_0}(u_1)$ across the full stopping
length $N = \mathrm{euclidLen}(a, b)$ for positive coprime integers $a$ and $b$. -/
theorem wSum_euclidSeq_compounded {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (wSum (euclidSeq a b 0) (euclidSeq a b 1) : ℝ) =
      (∑ k ∈ Finset.range (euclidLen a b),
        (-1 : ℝ) ^ k * ((euclidSeq a b 0 : ℝ) / (euclidSeq a b k : ℝ)) ^ 2 *
          euclidAuxF (euclidSeq a b k) (euclidSeq a b (k + 1))) +
      (-1 : ℝ) ^ euclidLen a b *
        ((euclidSeq a b 0 : ℝ) / (euclidSeq a b (euclidLen a b) : ℝ)) ^ 2 *
        (wSum (euclidSeq a b (euclidLen a b)) (euclidSeq a b (euclidLen a b + 1)) : ℝ) :=
  wSum_euclidSeq_telescope ha hb hab le_rfl

/-- Closed-form alternating formula for $\mathbf{W}_a(b)$ in terms of the Euclidean remainder
sequence $(u_k)_{k=0}^N$ for positive coprime integers $a$ and $b$. -/
theorem wSum_eq_euclidSeq_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (wSum a b : ℝ) =
      ((a : ℝ) ^ 2 / 12) *
        ∑ k ∈ Finset.range (euclidLen a b),
          (-1 : ℝ) ^ k *
            (((1 + (euclidSeq a b k : ℝ) ^ 2) * (1 + (euclidSeq a b (k + 1) : ℝ) ^ 2)) /
                ((euclidSeq a b k : ℝ) * (euclidSeq a b (k + 1) : ℝ)) -
              ((euclidSeq a b k : ℝ) - 3) * ((euclidSeq a b (k + 1) : ℝ) - 3)) := by
  have hcomp := wSum_euclidSeq_compounded ha hb hab
  have huN1 : euclidSeq a b (euclidLen a b + 1) = 0 :=
    euclidSeq_eq_zero_of_gt_euclidLen ha hb hab (Nat.lt_succ_self _)
  simp only [euclidSeq_zero, euclidSeq_one, huN1, Nat.cast_zero, wSum_zero_right, Int.cast_zero,
    mul_zero, add_zero] at hcomp
  rw [hcomp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have huk_pos : 0 < euclidSeq a b k := euclidSeq_pos_of_le_euclidLen ha hb hab hk.le
  have huk1_pos : 0 < euclidSeq a b (k + 1) := euclidSeq_pos_of_le_euclidLen ha hb hab hk
  have hukR : (euclidSeq a b k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr huk_pos.ne'
  have huk1R : (euclidSeq a b (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr huk1_pos.ne'
  rw [euclidAuxF_def]
  field_simp [hukR, huk1R]

/-- Closed-form Euclidean formula for $\mathbf{W}_a(b)$ for positive coprime integers $a$ and $b$
satisfying $a < b$. -/
theorem wSum_eq_euclidSeq_sum_of_lt {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) (hlt : a < b) :
    (wSum a b : ℝ) =
      ((a : ℝ) ^ 2 / 12) *
        ∑ k ∈ Finset.range (euclidLen a b),
          (-1 : ℝ) ^ k *
            (((1 + (euclidSeq a b k : ℝ) ^ 2) * (1 + (euclidSeq a b (k + 1) : ℝ) ^ 2)) /
                ((euclidSeq a b k : ℝ) * (euclidSeq a b (k + 1) : ℝ)) -
              ((euclidSeq a b k : ℝ) - 3) * ((euclidSeq a b (k + 1) : ℝ) - 3)) :=
  wSum_eq_euclidSeq_sum ha (lt_trans ha hlt) hab

/-- Closed-form Euclidean formula for $\mathbf{W}_a(b)$ indexed up to any $N \ge 1$ satisfying
$u_N = 1$. -/
theorem wSum_eq_euclidSeq_sum_of_eq_one {a b N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (hN1 : 1 ≤ N) (hN : euclidSeq a b N = 1) :
    (wSum a b : ℝ) =
      ((a : ℝ) ^ 2 / 12) *
        ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k *
            (((1 + (euclidSeq a b k : ℝ) ^ 2) * (1 + (euclidSeq a b (k + 1) : ℝ) ^ 2)) /
                ((euclidSeq a b k : ℝ) * (euclidSeq a b (k + 1) : ℝ)) -
              ((euclidSeq a b k : ℝ) - 3) * ((euclidSeq a b (k + 1) : ℝ) - 3)) := by
  rw [euclidLen_eq_of_euclidSeq_eq_one ha hb hab hN1 hN]
  exact wSum_eq_euclidSeq_sum ha hb hab

/-! ### Classical Dedekind sums, Dedekind's reciprocity law, and Euclidean closed forms -/

private lemma two_mul_sum_Ico_int {a : ℕ} (ha : 0 < a) :
    2 * ∑ k ∈ Finset.Ico 1 a, (k : ℤ) = ((a : ℤ) - 1) * (a : ℤ) := by
  have hins : Finset.Icc 0 (a - 1) = insert 0 (Finset.Ico 1 a) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hfaul : faulhaberSum 1 (a - 1) = ∑ k ∈ Finset.Ico 1 a, (k : ℤ) := by
    rw [faulhaberSum_def, hins, Finset.sum_insert (by simp)]
    simp
  rw [← hfaul, faulhaberSum_one_pred_mul ha]

private lemma sum_Ico_nat_cast {a : ℕ} (ha : 0 < a) :
    ∑ k ∈ Finset.Ico 1 a, (k : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
  have hcastR :
      ∑ k ∈ Finset.Ico 1 a, (k : ℝ) = ((∑ k ∈ Finset.Ico 1 a, (k : ℤ) : ℤ) : ℝ) := by
    simp only [Int.cast_sum, Int.cast_natCast]
  have h2R : 2 * ((∑ k ∈ Finset.Ico 1 a, (k : ℤ) : ℤ) : ℝ) = ((a : ℝ) - 1) * (a : ℝ) := by
    exact_mod_cast two_mul_sum_Ico_int ha
  rw [hcastR]
  linarith

private lemma sum_Ico_mod_coprime_real {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    ∑ k ∈ Finset.Ico 1 a, (((k * b) % a : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
  have hterm : ∀ k ∈ Finset.Ico 1 a,
      (((k * b) % a : ℕ) : ℤ) = (b : ℤ) * (k : ℤ) - (a : ℤ) * (((k * b) / a : ℕ) : ℤ) :=
    fun k _ ↦ by
      have hdiv : (a : ℤ) * (((k * b) / a : ℕ) : ℤ) + (((k * b) % a : ℕ) : ℤ) =
          (k : ℤ) * (b : ℤ) := by exact_mod_cast Nat.div_add_mod (k * b) a
      linarith
  have hS1 : ∑ k ∈ Finset.Ico 1 a, (((k * b) / a : ℕ) : ℤ) = floorPowerSum 1 a b := by
    rw [floorPowerSum_eq_sum_natDiv]; simp
  have hsumZ :
      2 * ∑ k ∈ Finset.Ico 1 a, (((k * b) % a : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS1]
    calc
      2 * ((b : ℤ) * (∑ k ∈ Finset.Ico 1 a, (k : ℤ)) - (a : ℤ) * floorPowerSum 1 a b)
        = (b : ℤ) * (2 * ∑ k ∈ Finset.Ico 1 a, (k : ℤ)) -
            (a : ℤ) * (2 * floorPowerSum 1 a b) := by ring
      _ = (b : ℤ) * (((a : ℤ) - 1) * (a : ℤ)) -
            (a : ℤ) * (((b : ℤ) - 1) * ((a : ℤ) - 1)) := by
          rw [two_mul_sum_Ico_int ha, floorPowerSum_one_coprime_mul hb ha hab.symm]
      _ = (a : ℤ) * ((a : ℤ) - 1) := by ring
  have hcastR :
      ∑ k ∈ Finset.Ico 1 a, (((k * b) % a : ℕ) : ℝ) =
        ((∑ k ∈ Finset.Ico 1 a, (((k * b) % a : ℕ) : ℤ) : ℤ) : ℝ) := by
    simp only [Int.cast_sum, Int.cast_natCast]
  have h2R :
      2 * ((∑ k ∈ Finset.Ico 1 a, (((k * b) % a : ℕ) : ℤ) : ℤ) : ℝ) =
        (a : ℝ) * ((a : ℝ) - 1) := by
    exact_mod_cast hsumZ
  rw [hcastR]
  linarith

/-- Expression of the classical Dedekind sum $s(b, a)$ in terms of $\mathbf{W}_a(b)$ for positive
coprime integers $a$ and $b$: $s(b, a) = \mathbf{W}_a(b) / a^2 - (a - 1) / 4$. -/
theorem dedekindSum_eq_wSum_sub {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (GaussSum.dedekindSum (b : ℤ) (a : ℤ) : ℝ) =
      (wSum a b : ℝ) / (a : ℝ) ^ 2 - ((a : ℝ) - 1) / 4 := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [dedekindSum_cast_eq_sum_Ico ha]
  have hterm : ∀ k ∈ Finset.Ico 1 a,
      Real.periodicBernoulli 1 (((k : ℝ) * (b : ℝ)) / (a : ℝ)) *
          Real.periodicBernoulli 1 ((k : ℝ) / (a : ℝ)) =
        ((((k : ℝ) * (((k * b) % a : ℕ) : ℝ)) / (a : ℝ) ^ 2 -
            (((k * b) % a : ℕ) : ℝ) / (2 * (a : ℝ))) -
          (k : ℝ) / (2 * (a : ℝ))) + (1 / 4 : ℝ) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hka⟩
    have hndvd_kb : ¬ (a : ℤ) ∣ ((k * b : ℕ) : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      intro hdvd
      have hak : a ∣ k := hab.dvd_of_dvd_mul_right hdvd
      exact absurd (Nat.le_of_dvd hk1 hak) (by omega)
    have hndvd_k : ¬ (a : ℤ) ∣ (k : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      intro hdvd
      exact absurd (Nat.le_of_dvd hk1 hdvd) (by omega)
    have hs1 := periodicBernoulli_one_div_of_not_dvd ha hndvd_kb
    have hs2 := periodicBernoulli_one_div_of_not_dvd ha hndvd_k
    rw [← natCast_mod_eq_int_emod (k * b) a, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_mul] at hs1
    rw [← natCast_mod_eq_int_emod k a, Nat.mod_eq_of_lt hka, Int.cast_natCast] at hs2
    rw [hs1, hs2]
    field_simp [haR]
    ring
  have hwR : ∑ k ∈ Finset.Ico 1 a, (k : ℝ) * (((k * b) % a : ℕ) : ℝ) = (wSum a b : ℝ) := by
    have hwZ : wSum a b = ∑ k ∈ Finset.Ico 1 a, (k : ℤ) * (((k * b) % a : ℕ) : ℤ) := by
      rw [wSum_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Nat.cast_mul b k, ← natCast_mod_eq_int_emod (b * k) a, Nat.mul_comm b k]
    rw [hwZ]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  have hconst : ∑ _k ∈ Finset.Ico 1 a, (1 / 4 : ℝ) = ((a : ℝ) - 1) / 4 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub ha]
    ring
  have hdiv_sum : ∀ f : ℕ → ℝ, ∀ c : ℝ,
      ∑ k ∈ Finset.Ico 1 a, f k / c = (∑ k ∈ Finset.Ico 1 a, f k) / c :=
    fun f c ↦ by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hdiv_sum, hdiv_sum, hdiv_sum, hwR,
    sum_Ico_mod_coprime_real ha hb hab, sum_Ico_nat_cast ha, hconst]
  field_simp [haR]
  ring

/-- Expression of $\mathbf{W}_a(b)$ in terms of the classical Dedekind sum $s(b, a)$ for positive
coprime integers $a$ and $b$: $\mathbf{W}_a(b) = a^2\bigl(s(b, a) + (a - 1) / 4\bigr)$. -/
theorem wSum_eq_dedekindSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (wSum a b : ℝ) =
      (a : ℝ) ^ 2 * ((GaussSum.dedekindSum (b : ℤ) (a : ℤ) : ℝ) + ((a : ℝ) - 1) / 4) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [dedekindSum_eq_wSum_sub ha hb hab]
  field_simp [haR]
  ring

/-- Dedekind's reciprocity law for positive coprime integers $a$ and $b$:
$s(b, a) + s(a, b) = -\frac{1}{4} + \frac{1}{12}\bigl(\frac{a}{b} + \frac{1}{a b} +
\frac{b}{a}\bigr)$. -/
theorem dedekindSum_reciprocity {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (GaussSum.dedekindSum (b : ℤ) (a : ℤ) : ℝ) +
        (GaussSum.dedekindSum (a : ℤ) (b : ℤ) : ℝ) =
      -(1 / 4 : ℝ) + (1 / 12 : ℝ) * ((a : ℝ) / (b : ℝ) + 1 / ((a : ℝ) * (b : ℝ)) +
        (b : ℝ) / (a : ℝ)) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hrec := wSum_reciprocity ha hb hab
  rw [wSum_eq_dedekindSum hb ha hab.symm, wSum_eq_dedekindSum ha hb hab] at hrec
  have hab2_ne : (a : ℝ) ^ 2 * (b : ℝ) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 haR) (pow_ne_zero 2 hbR)
  have hsum :
      (a : ℝ) ^ 2 * (b : ℝ) ^ 2 *
          ((GaussSum.dedekindSum (b : ℤ) (a : ℤ) : ℝ) +
            (GaussSum.dedekindSum (a : ℤ) (b : ℤ) : ℝ)) =
        (a : ℝ) ^ 2 * (b : ℝ) ^ 2 *
          (-(1 / 4 : ℝ) + (1 / 12 : ℝ) *
            ((a : ℝ) / (b : ℝ) + 1 / ((a : ℝ) * (b : ℝ)) + (b : ℝ) / (a : ℝ))) := by
    field_simp [haR, hbR] at hrec ⊢
    linarith
  exact mul_left_cancel₀ hab2_ne hsum

/-- Closed-form Euclidean formula for the classical Dedekind sum $s(b, a)$ for positive coprime
integers $a$ and $b$, expressed directly via the remainder sequence `euclidSeq a b` initialized at
$(u_0, u_1) = (a, b)$. -/
theorem dedekindSum_eq_euclidSeq_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (GaussSum.dedekindSum (b : ℤ) (a : ℤ) : ℝ) =
      (1 / 12 : ℝ) *
        (∑ k ∈ Finset.range (euclidLen a b),
          (-1 : ℝ) ^ k *
            (((1 + (euclidSeq a b k : ℝ) ^ 2) * (1 + (euclidSeq a b (k + 1) : ℝ) ^ 2)) /
                ((euclidSeq a b k : ℝ) * (euclidSeq a b (k + 1) : ℝ)) -
              ((euclidSeq a b k : ℝ) - 3) * ((euclidSeq a b (k + 1) : ℝ) - 3))) -
      ((a : ℝ) - 1) / 4 := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [dedekindSum_eq_wSum_sub ha hb hab, wSum_eq_euclidSeq_sum ha hb hab]
  field_simp [haR]

/-- Closed-form Euclidean formula for the classical Dedekind sum $s(b, a)$ for positive coprime
integers $a$ and $b$, expressed via the remainder sequence `euclidSeq b a` initialized at
$(u_0, u_1) = (b, a)$. -/
theorem dedekindSum_eq_euclidSeq_sum_swap {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (GaussSum.dedekindSum (b : ℤ) (a : ℤ) : ℝ) =
      ((b : ℝ) - 2) / 4 +
        (1 / 12 : ℝ) * ((a : ℝ) / (b : ℝ) + 1 / ((a : ℝ) * (b : ℝ)) + (b : ℝ) / (a : ℝ)) -
        (1 / 12 : ℝ) *
          ∑ k ∈ Finset.range (euclidLen b a),
            (-1 : ℝ) ^ k *
              (((1 + (euclidSeq b a k : ℝ) ^ 2) * (1 + (euclidSeq b a (k + 1) : ℝ) ^ 2)) /
                  ((euclidSeq b a k : ℝ) * (euclidSeq b a (k + 1) : ℝ)) -
                ((euclidSeq b a k : ℝ) - 3) * ((euclidSeq b a (k + 1) : ℝ) - 3)) := by
  have hrec := dedekindSum_reciprocity ha hb hab
  have hba := dedekindSum_eq_euclidSeq_sum hb ha hab.symm
  linarith

/-! ### Concrete intended-domain benchmarks -/

/-- Concrete multi-step coprime benchmark on $(a, b) = (5, 7)$, verifying joint hypothesis
satisfiability ($0 < 5$, $0 < 7$, $\gcd(5, 7) = 1$, $5 < 7$), stopping length
$\mathrm{euclidLen}(5, 7) = 4$ with remainder sequence $(5, 7, 5, 2, 1, 0)$, and exact values of
$\mathbf{S}_2(7, 5)$, $\mathbf{S}_3(7, 5)$, $\mathbf{W}_7(5)$, $\mathbf{W}_5(7)$, $s(7, 5)$, and
$s(5, 7)$. -/
theorem coprime_five_seven_benchmark :
    0 < 5 ∧ 0 < 7 ∧ Nat.Coprime 5 7 ∧ 5 < 7 ∧
      euclidLen 5 7 = 4 ∧
      (euclidSeq 5 7 0, euclidSeq 5 7 1, euclidSeq 5 7 2,
        euclidSeq 5 7 3, euclidSeq 5 7 4, euclidSeq 5 7 5) = (5, 7, 5, 2, 1, 0) ∧
      floorPowerSum 2 7 5 = 34 ∧
      floorPowerSum 3 7 5 = 108 ∧
      wSum 7 5 = 70 ∧
      wSum 5 7 = 25 ∧
      (GaussSum.dedekindSum 7 5 : ℝ) = 0 ∧
      (GaussSum.dedekindSum 5 7 : ℝ) = -(1 / 14 : ℝ) := by
  have hlen : euclidLen 5 7 = 4 := by
    rw [euclidLen_of_gt_one 5 (by decide), show 5 % 7 = 5 by decide,
      euclidLen_of_gt_one 7 (by decide), show 7 % 5 = 2 by decide,
      euclidLen_of_gt_one 5 (by decide), show 5 % 2 = 1 by decide, euclidLen_one]
  have hseq2 : euclidSeq 5 7 2 = 5 := by rw [euclidSeq_add_two]; simp
  have hseq3 : euclidSeq 5 7 3 = 2 := by rw [euclidSeq_add_two, hseq2]; simp
  have hseq4 : euclidSeq 5 7 4 = 1 := by rw [euclidSeq_add_two, hseq2, hseq3]; simp
  have hseq5 : euclidSeq 5 7 5 = 0 := by rw [euclidSeq_add_two, hseq3, hseq4]; simp
  have hS2 : floorPowerSum 2 7 5 = 34 := by rw [floorPowerSum_eq_sum_natDiv]; decide
  have hS3 : floorPowerSum 3 7 5 = 108 := by rw [floorPowerSum_eq_sum_natDiv]; decide
  have hw75 : wSum 7 5 = 70 := by rw [wSum_eq_sum]; decide
  have hw57 : wSum 5 7 = 25 := by rw [wSum_eq_sum]; decide
  have hw75Z : wSum 7 (5 : ℤ) = 70 := hw75
  have hw57Z : wSum 5 (7 : ℤ) = 25 := hw57
  have hded75 : (GaussSum.dedekindSum 7 5 : ℝ) = 0 := by
    have h := dedekindSum_eq_wSum_sub (a := 5) (b := 7) (by decide) (by decide) (by decide)
    change (GaussSum.dedekindSum 7 5 : ℝ) =
      ((wSum 5 (7 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ 2 - ((5 : ℝ) - 1) / 4 at h
    rw [h, hw57Z]; norm_num
  have hded57 : (GaussSum.dedekindSum 5 7 : ℝ) = -(1 / 14 : ℝ) := by
    have h := dedekindSum_eq_wSum_sub (a := 7) (b := 5) (by decide) (by decide) (by decide)
    change (GaussSum.dedekindSum 5 7 : ℝ) =
      ((wSum 7 (5 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ 2 - ((7 : ℝ) - 1) / 4 at h
    rw [h, hw75Z]; norm_num
  refine ⟨by decide, by decide, by decide, by decide, hlen, ?_, hS2, hS3, hw75, hw57, hded75,
    hded57⟩
  simp [hseq2, hseq3, hseq4, hseq5]

/-- Concrete non-coprime benchmark on $(n, m) = (12, 8)$ with $\gcd(12, 8) = 4 > 1$, verifying the
exact values of $\mathbf{S}_2(12, 8)$, $\mathbf{S}_3(12, 8)$, and $\mathbf{W}_{12}(8)$. -/
theorem noncoprime_twelve_eight_benchmark :
    0 < 12 ∧ 0 < 8 ∧ Nat.gcd 12 8 = 4 ∧
      floorPowerSum 2 12 8 = 196 ∧
      floorPowerSum 3 12 8 = 1072 ∧
      wSum 12 8 = 280 := by
  have hS2 : floorPowerSum 2 12 8 = 196 := by rw [floorPowerSum_eq_sum_natDiv]; decide
  have hS3 : floorPowerSum 3 12 8 = 1072 := by rw [floorPowerSum_eq_sum_natDiv]; decide
  have hw : wSum 12 8 = 280 := by rw [wSum_eq_sum]; decide
  exact ⟨by decide, by decide, by decide, hS2, hS3, hw⟩

end Papers.arxiv_2507_11666

end
