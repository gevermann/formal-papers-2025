module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jialai She,
"Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square Factors",
arXiv:2507.16828 (2025-09-24 revision), https://arxiv.org/abs/2507.16828.
Original paper copyright (c) 2025 Jialai She, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumberTheory.Diophantine.PureCubicUnit
public import Papers.arxiv_2507_16828.ElementaryLemmas

import PaperLib.NumberTheory.Diophantine.TzanakisCubic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Cubic Equations $u^2 \pm u + 1 = v^3$ and $u^3 - d v^3 = 1$

This module formalizes the paper's cubic Diophantine classifications beyond the elementary
preparatory lemmas:

1. **Nagell–Ljunggren cyclotomic-cube projections**: integer values of $u$ for which
   $u^2 + u + 1 = v^3$ or $u^2 - u + 1 = v^3$ is solvable in $v \in \mathbb{Z}$, obtained by
   projecting `Int.sq_add_self_add_one_eq_cube_iff` and `Int.sq_sub_self_add_one_eq_cube_iff`
   from `PaperLib.NumberTheory.Diophantine.TzanakisCubic`.
2. **Cube-difference equations $u^3 - d v^3 = 1$ ($d \in \{4, 18, 36\}$) and sign-reversed
   helpers**: for $d \in \{4, 18, 36\}$, reducing $u^3 - d v^3 = 1$ modulo $9$ forces
   $3 \mid u - 1$ (and $3 \mid v$ when $d = 4$). Factoring $u^3 - 1 = (u - 1)(u^2 + u + 1)$ with
   $\gcd(u - 1, u^2 + u + 1) = 3$ and $v_3(u^2 + u + 1) = 1$ extracts $u^2 + u + 1 = 3 s^3$,
   whose only solutions $u \in \{-2, 1\}$ leave $(u, v) = (1, 0)$ once parity rules out $u = -2$.
   Sign reversal also classifies $2 u^3 - v^3 = 1$ and $18 u^3 - v^3 = 1$.

## Main declarations

- `exists_cube_eq_sq_add_self_add_one_iff`:
  $(\exists v \in \mathbb{Z},\, u^2 + u + 1 = v^3) \iff u \in \{-19, -1, 0, 18\}$.
- `exists_cube_eq_sq_sub_self_add_one_iff`:
  $(\exists v \in \mathbb{Z},\, u^2 - u + 1 = v^3) \iff u \in \{-18, 0, 1, 19\}$.
- `cube_sub_four_mul_cube_eq_one_iff`: $u^3 - 4 v^3 = 1 \iff u = 1 \wedge v = 0$.
- `cube_sub_eighteen_mul_cube_eq_one_iff`: $u^3 - 18 v^3 = 1 \iff u = 1 \wedge v = 0$.
- `cube_sub_thirtySix_mul_cube_eq_one_iff`: $u^3 - 36 v^3 = 1 \iff u = 1 \wedge v = 0$.
- `cube_sub_mem_four_eighteen_thirtySix_mul_cube_eq_one_iff`: combined classification for
  $d \in \{4, 18, 36\}$.
- `two_mul_cube_sub_cube_eq_one_iff`:
  $2 u^3 - v^3 = 1 \iff (u = 0 \wedge v = -1) \vee (u = 1 \wedge v = 1)$.
- `eighteen_mul_cube_sub_cube_eq_one_iff`: $18 u^3 - v^3 = 1 \iff u = 0 \wedge v = -1$.

## Source correspondence

- `arXiv:2507.16828` (2025-09-24 revision, `nt-19.tex`):
  - Lemma 2: provided via `public import` of `PureCubicUnit`
    (`Int.sq_add_self_add_one_eq_three_mul_cube_iff`,
    `Int.sq_sub_self_add_one_eq_three_mul_cube_iff`).
  - Lemma 3: `exists_cube_eq_sq_add_self_add_one_iff`,
    `exists_cube_eq_sq_sub_self_add_one_iff`.
  - Lemma 7: provided via `public import` of `PureCubicUnit`
    (`Int.cube_sub_two_mul_cube_eq_one_iff`).
  - Lemma 8: `cube_sub_four_mul_cube_eq_one_iff`,
    `cube_sub_eighteen_mul_cube_eq_one_iff`, `cube_sub_thirtySix_mul_cube_eq_one_iff`,
    `cube_sub_mem_four_eighteen_thirtySix_mul_cube_eq_one_iff`.
  - Section 4 (`\label{mycor}` proof, sign-reversed cube-difference equations):
    `two_mul_cube_sub_cube_eq_one_iff`, `eighteen_mul_cube_sub_cube_eq_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16828

open Int

/-! ### 1. Cyclotomic-Cube Projections ($u^2 \pm u + 1 = v^3$) -/

/-- The integer values of $u$ for which $u^2 + u + 1$ is a cube in $\mathbb{Z}$ are
$-19, -1, 0, 18$. -/
theorem exists_cube_eq_sq_add_self_add_one_iff {u : ℤ} :
    (∃ v : ℤ, u ^ 2 + u + 1 = v ^ 3) ↔ u = -19 ∨ u = -1 ∨ u = 0 ∨ u = 18 := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, ?_⟩
  · rcases sq_add_self_add_one_eq_cube_iff.mp hv with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨7, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨7, by norm_num⟩

/-- The integer values of $u$ for which $u^2 - u + 1$ is a cube in $\mathbb{Z}$ are
$-18, 0, 1, 19$. -/
theorem exists_cube_eq_sq_sub_self_add_one_iff {u : ℤ} :
    (∃ v : ℤ, u ^ 2 - u + 1 = v ^ 3) ↔ u = -18 ∨ u = 0 ∨ u = 1 ∨ u = 19 := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, ?_⟩
  · rcases sq_sub_self_add_one_eq_cube_iff.mp hv with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨7, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨7, by norm_num⟩

/-! ### 2. Cube-Difference Equations $u^3 - d v^3 = 1$ ($d \in \{4, 18, 36\}$) -/

private lemma three_dvd_of_three_mul_zmod_nine_eq_zero {x : ℤ}
    (h : 3 * (x : ZMod 9) = 0) : (3 : ℤ) ∣ x := by
  have h9 : ((9 : ℕ) : ℤ) ∣ 3 * x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * x) 9).mp (by push_cast; exact h)
  obtain ⟨k, hk⟩ := h9
  have hk' : 3 * x = 9 * k := by simpa using hk
  exact ⟨k, by omega⟩

private lemma three_dvd_sub_one_and_dvd_of_cube_sub_four_mul_cube {u v : ℤ}
    (h : u ^ 3 - 4 * v ^ 3 = 1) : (3 : ℤ) ∣ u - 1 ∧ (3 : ℤ) ∣ v := by
  have hmod : ∀ a b : ZMod 9, a ^ 3 - 4 * b ^ 3 = 1 → 3 * (a - 1) = 0 ∧ 3 * b = 0 := by
    decide
  have hcast : (u : ZMod 9) ^ 3 - 4 * (v : ZMod 9) ^ 3 = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod 9) h
    push_cast at this
    exact this
  obtain ⟨hu9, hv9⟩ := hmod (u : ZMod 9) (v : ZMod 9) hcast
  exact ⟨three_dvd_of_three_mul_zmod_nine_eq_zero (by push_cast; exact hu9),
    three_dvd_of_three_mul_zmod_nine_eq_zero hv9⟩

private lemma three_dvd_sub_one_of_cube_sub_nine_mul {k u v : ℤ}
    (h : u ^ 3 - 9 * k * v ^ 3 = 1) : (3 : ℤ) ∣ u - 1 := by
  have hmod : ∀ a : ZMod 9, a ^ 3 = 1 → 3 * (a - 1) = 0 := by decide
  have hcast : (u : ZMod 9) ^ 3 = 1 := by
    have h9 : (9 : ZMod 9) = 0 := by decide
    have := congrArg (Int.cast : ℤ → ZMod 9) h
    push_cast at this
    rw [h9, zero_mul, zero_mul, sub_zero] at this
    exact this
  exact three_dvd_of_three_mul_zmod_nine_eq_zero (by push_cast; exact hmod (u : ZMod 9) hcast)

private lemma cube_sub_one_eq_nine_mul_two_pow_three_pow {k l : ℕ} (hk : 1 ≤ k) {u w : ℤ}
    (h3 : (3 : ℤ) ∣ u - 1)
    (heq : u ^ 3 - 1 = 9 * ((2 : ℤ) ^ k * (3 : ℤ) ^ l) * w ^ 3) :
    u = 1 ∧ w = 0 := by
  have hgcd3 : Int.gcd (u - 1) (u ^ 2 + u + 1) = 3 := by
    rw [gcd_sub_one_sq_add_self_add_one u]
    apply Nat.dvd_antisymm
    · rw [← Int.natCast_dvd_natCast]
      exact Int.gcd_dvd_right (u - 1) 3
    · rw [← Int.natCast_dvd_natCast]
      exact Int.dvd_coe_gcd h3 dvd_rfl
  obtain ⟨a, ha⟩ := id h3
  have hb_raw := Int.gcd_dvd_right (u - 1) (u ^ 2 + u + 1)
  rw [hgcd3] at hb_raw
  norm_num at hb_raw
  obtain ⟨b, hb⟩ := hb_raw
  have hgcd_ab : Int.gcd a b = 1 := by
    have hmul : 3 * Int.gcd a b = 3 * 1 := by
      calc
        3 * Int.gcd a b = Int.gcd ((3 : ℤ) * a) ((3 : ℤ) * b) :=
          (Int.gcd_mul_left 3 a b).symm
        _ = 3 := by rw [← ha, ← hb, hgcd3]
        _ = 3 * 1 := (Nat.mul_one 3).symm
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  have hgcd_ba : Int.gcd b a = 1 := by rwa [Int.gcd_comm]
  have hb_pos : 0 < b := by
    have hpos := sq_add_self_add_one_pos u
    omega
  have hb_ndvd3 : ¬ (3 : ℤ) ∣ b := by
    intro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by omega
    have hval := padicValInt_three_sq_add_self_add_one h3
    have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
    have heq1 : u ^ 2 + u + 1 = (q * (3 : ℕ)) * (3 : ℕ) := by
      rw [hb, hq]
      push_cast
      ring
    have hq3_ne : q * (3 : ℕ) ≠ 0 := mul_ne_zero hq_ne (by decide)
    rw [heq1, padicValInt_mul_eq_succ _ hq3_ne, padicValInt_mul_eq_succ _ hq_ne] at hval
    omega
  have hb_ndvd2 : ¬ (2 : ℤ) ∣ b := by
    intro ⟨q, hq⟩
    have hmod : ∀ z : ZMod 2, z ^ 2 + z + 1 ≠ 0 := by decide
    have hzero : (u : ZMod 2) ^ 2 + (u : ZMod 2) + 1 = 0 := by
      have heq2 : u ^ 2 + u + 1 = 2 * (3 * q) := by omega
      have h20 : (2 : ZMod 2) = 0 := by decide
      have := congrArg (Int.cast : ℤ → ZMod 2) heq2
      push_cast at this
      rw [h20, zero_mul] at this
      exact this
    exact hmod (u : ZMod 2) hzero
  have hba : b * a = ((2 : ℤ) ^ k * (3 : ℤ) ^ l) * w ^ 3 := by
    have hfac : (3 * b) * (3 * a) = 9 * (((2 : ℤ) ^ k * (3 : ℤ) ^ l) * w ^ 3) := by
      rw [← hb, ← ha]
      linear_combination heq
    linarith
  have h2_int : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have h3_int : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hcop2 : IsCoprime b (2 : ℤ) := (h2_int.coprime_iff_not_dvd.mpr hb_ndvd2).symm
  have hcop3 : IsCoprime b (3 : ℤ) := (h3_int.coprime_iff_not_dvd.mpr hb_ndvd3).symm
  have hgcd_bc : Int.gcd b ((2 : ℤ) ^ k * (3 : ℤ) ^ l) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (hcop2.pow_right.mul_right hcop3.pow_right)
  obtain ⟨s, hs⟩ := exists_cube_of_mul_eq_mul_cube_of_isCoprime hgcd_ba hgcd_bc hba
  have hsq : u ^ 2 + u + 1 = 3 * s ^ 3 := by rw [hb, hs]
  rcases sq_add_self_add_one_eq_three_mul_cube_iff.mp hsq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exfalso
    have hc_neg : (2 : ℤ) ^ k * (3 : ℤ) ^ l * w ^ 3 = -1 := by linarith
    have hk_pow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hdvd : (2 : ℤ) ∣ (-1 : ℤ) := by
      refine ⟨(2 : ℤ) ^ (k - 1) * (3 : ℤ) ^ l * w ^ 3, ?_⟩
      rw [hk_pow] at hc_neg
      linarith
    omega
  · have hc_ne : 9 * ((2 : ℤ) ^ k * (3 : ℤ) ^ l) ≠ 0 := by positivity
    have hw3 : w ^ 3 = 0 := (mul_eq_zero.mp (by linarith :
      9 * ((2 : ℤ) ^ k * (3 : ℤ) ^ l) * w ^ 3 = 0)).resolve_left hc_ne
    have hw0 : w = 0 := by
      rcases mul_eq_zero.mp (show w * (w * w) = 0 by linear_combination hw3) with rfl | h2
      · rfl
      · rcases mul_eq_zero.mp h2 with rfl | rfl <;> rfl
    exact ⟨rfl, hw0⟩

/-- The Diophantine equation $u^3 - 4 v^3 = 1$ over $\mathbb{Z}$ has the unique solution
$(u, v) = (1, 0)$. -/
theorem cube_sub_four_mul_cube_eq_one_iff {u v : ℤ} :
    u ^ 3 - 4 * v ^ 3 = 1 ↔ u = 1 ∧ v = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  obtain ⟨h3u, ⟨w, rfl⟩⟩ := three_dvd_sub_one_and_dvd_of_cube_sub_four_mul_cube h
  have heq : u ^ 3 - 1 = 9 * ((2 : ℤ) ^ 2 * (3 : ℤ) ^ 1) * w ^ 3 := by linear_combination h
  obtain ⟨rfl, rfl⟩ := cube_sub_one_eq_nine_mul_two_pow_three_pow (by decide) h3u heq
  exact ⟨rfl, by norm_num⟩

/-- The Diophantine equation $u^3 - 18 v^3 = 1$ over $\mathbb{Z}$ has the unique solution
$(u, v) = (1, 0)$. -/
theorem cube_sub_eighteen_mul_cube_eq_one_iff {u v : ℤ} :
    u ^ 3 - 18 * v ^ 3 = 1 ↔ u = 1 ∧ v = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have h9 : u ^ 3 - 9 * 2 * v ^ 3 = 1 := by linear_combination h
  have h3u := three_dvd_sub_one_of_cube_sub_nine_mul h9
  have heq : u ^ 3 - 1 = 9 * ((2 : ℤ) ^ 1 * (3 : ℤ) ^ 0) * v ^ 3 := by linear_combination h
  exact cube_sub_one_eq_nine_mul_two_pow_three_pow (by decide) h3u heq

/-- The Diophantine equation $u^3 - 36 v^3 = 1$ over $\mathbb{Z}$ has the unique solution
$(u, v) = (1, 0)$. -/
theorem cube_sub_thirtySix_mul_cube_eq_one_iff {u v : ℤ} :
    u ^ 3 - 36 * v ^ 3 = 1 ↔ u = 1 ∧ v = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have h9 : u ^ 3 - 9 * 4 * v ^ 3 = 1 := by linear_combination h
  have h3u := three_dvd_sub_one_of_cube_sub_nine_mul h9
  have heq : u ^ 3 - 1 = 9 * ((2 : ℤ) ^ 2 * (3 : ℤ) ^ 0) * v ^ 3 := by linear_combination h
  exact cube_sub_one_eq_nine_mul_two_pow_three_pow (by decide) h3u heq

/-- For $d \in \{4, 18, 36\}$, the Diophantine equation $u^3 - d v^3 = 1$ over $\mathbb{Z}$ has
the unique solution $(u, v) = (1, 0)$. -/
theorem cube_sub_mem_four_eighteen_thirtySix_mul_cube_eq_one_iff {d u v : ℤ}
    (hd : d ∈ ({4, 18, 36} : Set ℤ)) : u ^ 3 - d * v ^ 3 = 1 ↔ u = 1 ∧ v = 0 := by
  rcases hd with rfl | rfl | rfl
  · exact cube_sub_four_mul_cube_eq_one_iff
  · exact cube_sub_eighteen_mul_cube_eq_one_iff
  · exact cube_sub_thirtySix_mul_cube_eq_one_iff

/-- The Diophantine equation $2 u^3 - v^3 = 1$ over $\mathbb{Z}$ has the sole solutions
$(u, v) \in \{(0, -1), (1, 1)\}$. -/
theorem two_mul_cube_sub_cube_eq_one_iff {u v : ℤ} :
    2 * u ^ 3 - v ^ 3 = 1 ↔ (u = 0 ∧ v = -1) ∨ (u = 1 ∧ v = 1) := by
  have heq : 2 * u ^ 3 - v ^ 3 = (-v) ^ 3 - 2 * (-u) ^ 3 := by ring
  rw [heq, cube_sub_two_mul_cube_eq_one_iff]
  constructor
  · rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- The Diophantine equation $18 u^3 - v^3 = 1$ over $\mathbb{Z}$ has the unique solution
$(u, v) = (0, -1)$. -/
theorem eighteen_mul_cube_sub_cube_eq_one_iff {u v : ℤ} :
    18 * u ^ 3 - v ^ 3 = 1 ↔ u = 0 ∧ v = -1 := by
  have heq : 18 * u ^ 3 - v ^ 3 = (-v) ^ 3 - 18 * (-u) ^ 3 := by ring
  rw [heq, cube_sub_eighteen_mul_cube_eq_one_iff]
  constructor
  · rintro ⟨hv, hu⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hu, hv⟩
    exact ⟨by omega, by omega⟩

end Papers.arxiv_2507_16828
