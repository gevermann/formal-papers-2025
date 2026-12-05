module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "Elementary Proofs and
   Generalizations of Recent Congruences of Thejitha and Fathima", arXiv:2510.01572,
   https://arxiv.org/abs/2510.01572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01572.ModThreeDissections

/-!
# Congruences Modulo $3$ for Odd-Colored Partitions

Formalization of all Section 1 and Section 4 modulo-$3$ congruences from James A. Sellers,
*"Elementary Proofs and Generalizations of Recent Congruences of Thejitha and Fathima"*
(`arXiv:2510.01572`). All results are proved under standard Lean axioms.

## Main declarations

* `thm_mod3_divisibilities`: Theorem 4.1 (`thm:mod3_divisibilities`), stating
  $a_{3t+2}(27n + 18 + t) \equiv 0 \pmod{3}$ for $0 \le t \le 8$ and all $n \ge 0$.
* `thm_mod3_internal_congruences`: the Section 4 internal congruence theorem, stating
  $a_{3t+2}(27n + r_t) \equiv a_{3t+2}(3n + s_t) \pmod{3}$ for $0 \le t \le 8$ and all $n \ge 0$.
* `a5_27n_19_mod_three`, `a5_27n_10_eq_3n_1_mod_three`, `a5_81n_10_eq_9n_1_mod_three`:
  the intermediate $a_5$ congruences from the proof of Theorem 1.3.
* `thm_TF_mod3`: Theorem 1.3 (`thm:TF_mod3`), stating
  $a_5(3^{2\alpha + 3} n + (153 \cdot 3^{2\alpha} - 1)/8) \equiv 0 \pmod{3}$ for all
  $\alpha, n \ge 0$.
* `cor_new_inf_families_mod3_a20`, `cor_new_inf_families_mod3_a23`,
  `cor_new_inf_families_mod3`: Corollary 4.3 (`cor:new_inf_families_mod3`), giving the infinite
  modulo-$3$ congruence families for $a_{20}$ and $a_{23}$.
* `cor_mod3_fullgeneralization`: Corollary 4.4 (`mod3_fullgeneralization`), stating
  $a_{27j + 3t + 2}(27n + 18 + t) \equiv 0 \pmod{3}$ for all $j \ge 0$, $0 \le t \le 8$, and
  $n \ge 0$.

## Source correspondence

Corresponds to `Thejitha_Fathima_ElementaryProofs_Oct1_2025.tex`
(`arXiv:2510.01572`): Theorem 1.3 (`\label{thm:TF_mod3}`), Section 4 intermediate congruences
(lines 310–342), Theorem 4.1 (`\label{thm:mod3_divisibilities}`), the internal congruence theorem
(lines 749–768), Corollary 4.3 (`\label{cor:new_inf_families_mod3}`), and Corollary 4.4
(`\label{mod3_fullgeneralization}`).
-/

public section

namespace Papers.arxiv_2510_01572

/-! ### Theorem 4.1 and Theorem 4.2 -/

/-- Modulo-$3$ divisibilities for odd-colored partition counts: for $0 \le t \le 8$ and all
$n \ge 0$, $a_{3t + 2}(27 n + (18 + t)) \equiv 0 \pmod{3}$. -/
theorem thm_mod3_divisibilities (t : ℕ) (ht : t ≤ 8) (n : ℕ) :
    oddColoredPartitionCount (3 * t + 2) (27 * n + (18 + t)) ≡ 0 [MOD 3] :=
  oddColoredPartitionCount_modEq_zero_of_dissect_eq_zero
    (dissect_27_mod3_divisibility_zero t ht) n

/-- Internal congruences modulo $3$ for odd-colored partition counts: for $0 \le t \le 8$ and all
$n \ge 0$, $a_{3t + 2}(27 n + r_t) \equiv a_{3t + 2}(3 n + s_t) \pmod{3}$, where `rShift t` is
$t$ for even $t$ and $t + 9$ for odd $t$, and `sShift t` is $0$ for even $t$ and $1$ for odd
$t$. -/
theorem thm_mod3_internal_congruences (t : ℕ) (ht : t ≤ 8) (n : ℕ) :
    oddColoredPartitionCount (3 * t + 2) (27 * n + rShift t) ≡
      oddColoredPartitionCount (3 * t + 2) (3 * n + sShift t) [MOD 3] :=
  oddColoredPartitionCount_modEq_of_dissect_eq (dissect_27_eq_dissect_3_mod_three t ht) n

/-- Base divisibility modulo $3$ for $a_5$: $a_5(27 n + 19) \equiv 0 \pmod{3}$ for all
$n \ge 0$. -/
theorem a5_27n_19_mod_three (n : ℕ) :
    oddColoredPartitionCount 5 (27 * n + 19) ≡ 0 [MOD 3] := by
  simpa only [show 3 * 1 + 2 = 5 by decide, show 18 + 1 = 19 by decide] using
    thm_mod3_divisibilities 1 (by decide) n

/-- Internal congruence modulo $3$ for $a_5$:
$a_5(27 n + 10) \equiv a_5(3 n + 1) \pmod{3}$ for all $n \ge 0$. -/
theorem a5_27n_10_eq_3n_1_mod_three (n : ℕ) :
    oddColoredPartitionCount 5 (27 * n + 10) ≡ oddColoredPartitionCount 5 (3 * n + 1) [MOD 3] := by
  have h := thm_mod3_internal_congruences 1 (by decide) n
  rwa [show 3 * 1 + 2 = 5 by decide, rShift_odd (by decide), sShift_odd (by decide)] at h

/-- Scaled internal congruence modulo $3$ for $a_5$:
$a_5(81 n + 10) \equiv a_5(9 n + 1) \pmod{3}$ for all $n \ge 0$. -/
theorem a5_81n_10_eq_9n_1_mod_three (n : ℕ) :
    oddColoredPartitionCount 5 (81 * n + 10) ≡ oddColoredPartitionCount 5 (9 * n + 1) [MOD 3] := by
  simpa only [show 27 * (3 * n) + 10 = 81 * n + 10 by ring,
    show 3 * (3 * n) + 1 = 9 * n + 1 by ring] using a5_27n_10_eq_3n_1_mod_three (3 * n)

/-! ### Exact Division Guards and Infinite Families Modulo $3$ -/

private lemma three_pow_two_mul_mod_eight (α : ℕ) : ∃ q : ℕ, 3 ^ (2 * α) = 8 * q + 1 := by
  induction α with
  | zero => exact ⟨0, by decide⟩
  | succ α ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨9 * q + 1, ?_⟩
    rw [show 2 * (α + 1) = 2 * α + 2 by ring, pow_add, hq]
    ring

private def shiftOffset (t α : ℕ) : ℕ :=
  ((8 * (18 + t) + t) * 3 ^ (2 * α) - t) / 8

private lemma eight_mul_shiftOffset_add (t α : ℕ) :
    8 * shiftOffset t α + t = (8 * (18 + t) + t) * 3 ^ (2 * α) := by
  obtain ⟨q, hq⟩ := three_pow_two_mul_mod_eight α
  have hnum : (8 * (18 + t) + t) * 3 ^ (2 * α) - t =
      8 * ((18 + t) * (8 * q + 1) + t * q) := by
    rw [hq]
    have hprod : (8 * (18 + t) + t) * (8 * q + 1) =
        8 * ((18 + t) * (8 * q + 1) + t * q) + t := by ring
    omega
  have hdiv : shiftOffset t α = (18 + t) * (8 * q + 1) + t * q := by
    rw [shiftOffset, hnum, Nat.mul_div_right _ (by decide)]
  rw [hdiv, hq]
  ring

/-- Exactness guard for the offset $(153 \cdot 3^{2\alpha} - 1) / 8$:
$1 \le 153 \cdot 3^{2\alpha}$ and $8 \mid 153 \cdot 3^{2\alpha} - 1$ for all $\alpha \ge 0$. -/
theorem eight_dvd_153_mul_three_pow_sub_one (α : ℕ) :
    1 ≤ 153 * 3 ^ (2 * α) ∧ 8 ∣ 153 * 3 ^ (2 * α) - 1 := by
  have h := eight_mul_shiftOffset_add 1 α
  rw [show 8 * (18 + 1) + 1 = 153 by decide] at h
  exact ⟨by omega, ⟨shiftOffset 1 α, by omega⟩⟩

/-- Exactness guard for the offset $(198 \cdot 3^{2\alpha} - 6) / 8$:
$6 \le 198 \cdot 3^{2\alpha}$ and $8 \mid 198 \cdot 3^{2\alpha} - 6$ for all $\alpha \ge 0$. -/
theorem eight_dvd_198_mul_three_pow_sub_six (α : ℕ) :
    6 ≤ 198 * 3 ^ (2 * α) ∧ 8 ∣ 198 * 3 ^ (2 * α) - 6 := by
  have h := eight_mul_shiftOffset_add 6 α
  rw [show 8 * (18 + 6) + 6 = 198 by decide] at h
  exact ⟨by omega, ⟨shiftOffset 6 α, by omega⟩⟩

/-- Exactness guard for the offset $(207 \cdot 3^{2\alpha} - 7) / 8$:
$7 \le 207 \cdot 3^{2\alpha}$ and $8 \mid 207 \cdot 3^{2\alpha} - 7$ for all $\alpha \ge 0$. -/
theorem eight_dvd_207_mul_three_pow_sub_seven (α : ℕ) :
    7 ≤ 207 * 3 ^ (2 * α) ∧ 8 ∣ 207 * 3 ^ (2 * α) - 7 := by
  have h := eight_mul_shiftOffset_add 7 α
  rw [show 8 * (18 + 7) + 7 = 207 by decide] at h
  exact ⟨by omega, ⟨shiftOffset 7 α, by omega⟩⟩

private lemma shiftOffset_zero (t : ℕ) : shiftOffset t 0 = 18 + t := by
  have h := eight_mul_shiftOffset_add t 0
  rw [mul_zero, pow_zero, mul_one] at h
  omega

private lemma shiftOffset_succ (t α : ℕ) :
    shiftOffset t (α + 1) = 9 * shiftOffset t α + t := by
  have h1 := eight_mul_shiftOffset_add t (α + 1)
  have h0 := eight_mul_shiftOffset_add t α
  have hpow : 3 ^ (2 * (α + 1)) = 9 * 3 ^ (2 * α) := by
    rw [show 2 * (α + 1) = 2 * α + 2 by ring, pow_add]
    ring
  rw [hpow, mul_left_comm, ← h0] at h1
  omega

private lemma shiftOffset_ge (t α : ℕ) : 18 + t ≤ shiftOffset t α := by
  induction α with
  | zero => rw [shiftOffset_zero]
  | succ α ih => rw [shiftOffset_succ]; omega

private lemma shiftOffset_mod_three {t : ℕ} (ht0 : (18 + t) % 3 = sShift t) (α : ℕ) :
    shiftOffset t α % 3 = sShift t := by
  induction α with
  | zero => rwa [shiftOffset_zero]
  | succ α _ =>
    rw [shiftOffset_succ]
    omega

private lemma mod3_infinite_family_of_shift {t : ℕ} (ht : t ≤ 8)
    (ht0 : (18 + t) % 3 = sShift t) (α n : ℕ) :
    oddColoredPartitionCount (3 * t + 2) (3 ^ (2 * α + 3) * n + shiftOffset t α) ≡
      0 [MOD 3] := by
  induction α generalizing n with
  | zero =>
    rw [mul_zero, zero_add, show 3 ^ 3 = 27 by decide, shiftOffset_zero]
    exact thm_mod3_divisibilities t ht n
  | succ α ih =>
    have hs : sShift t ≤ 1 := by rw [sShift_def]; split_ifs <;> decide
    have hge : sShift t ≤ shiftOffset t α := hs.trans (by have := shiftOffset_ge t α; omega)
    have hmod : shiftOffset t α % 3 = sShift t := shiftOffset_mod_three ht0 α
    have h3q : 3 * ((shiftOffset t α - sShift t) / 3) + sShift t = shiftOffset t α := by omega
    let m : ℕ := 3 ^ (2 * α + 2) * n + (shiftOffset t α - sShift t) / 3
    have hstep : 3 * m + sShift t = 3 ^ (2 * α + 3) * n + shiftOffset t α := by
      dsimp only [m]
      rw [mul_add, ← mul_assoc, ← pow_succ', show 2 * α + 2 + 1 = 2 * α + 3 by ring, add_assoc, h3q]
    have hrs : rShift t = 9 * sShift t + t := by
      rcases Nat.even_or_odd t with he | ho
      · rw [rShift_even he, sShift_even he, mul_zero, zero_add]
      · rw [rShift_odd ho, sShift_odd ho]
        omega
    have hbig : 27 * m + rShift t =
        3 ^ (2 * (α + 1) + 3) * n + shiftOffset t (α + 1) := by
      dsimp only [m]
      rw [shiftOffset_succ, hrs,
        show 27 * (3 ^ (2 * α + 2) * n + (shiftOffset t α - sShift t) / 3) + (9 * sShift t + t) =
          (27 * 3 ^ (2 * α + 2)) * n + (9 * (3 * ((shiftOffset t α - sShift t) / 3) + sShift t) + t)
          by ring,
        h3q, show (27 : ℕ) = 3 ^ 3 by decide, ← pow_add,
        show 3 + (2 * α + 2) = 2 * (α + 1) + 3 by ring]
    rw [← hbig]
    refine (thm_mod3_internal_congruences t ht m).trans ?_
    rw [hstep]
    exact ih n

/-- Infinite family of modulo-$3$ congruences for $a_5$: for all $\alpha \ge 0$ and all $n \ge 0$,
$a_5\bigl(3^{2\alpha + 3} n + \frac{153 \cdot 3^{2\alpha} - 1}{8}\bigr) \equiv 0 \pmod{3}$. -/
theorem thm_TF_mod3 (α n : ℕ) :
    oddColoredPartitionCount 5
        (3 ^ (2 * α + 3) * n + (153 * 3 ^ (2 * α) - 1) / 8) ≡ 0 [MOD 3] := by
  have h := mod3_infinite_family_of_shift (t := 1) (by decide)
    (by rw [sShift_odd (by decide)]) α n
  simpa only [show 3 * 1 + 2 = 5 by decide, shiftOffset,
    show 8 * (18 + 1) + 1 = 153 by decide] using h

/-- Infinite family of modulo-$3$ congruences for $a_{20}$: for all $\alpha \ge 0$ and all
$n \ge 0$,
$a_{20}\bigl(3^{2\alpha + 3} n + \frac{198 \cdot 3^{2\alpha} - 6}{8}\bigr) \equiv 0 \pmod{3}$. -/
theorem cor_new_inf_families_mod3_a20 (α n : ℕ) :
    oddColoredPartitionCount 20
        (3 ^ (2 * α + 3) * n + (198 * 3 ^ (2 * α) - 6) / 8) ≡ 0 [MOD 3] := by
  have h := mod3_infinite_family_of_shift (t := 6) (by decide)
    (by rw [sShift_even (by decide)]) α n
  simpa only [show 3 * 6 + 2 = 20 by decide, shiftOffset,
    show 8 * (18 + 6) + 6 = 198 by decide] using h

/-- Infinite family of modulo-$3$ congruences for $a_{23}$: for all $\alpha \ge 0$ and all
$n \ge 0$,
$a_{23}\bigl(3^{2\alpha + 3} n + \frac{207 \cdot 3^{2\alpha} - 7}{8}\bigr) \equiv 0 \pmod{3}$. -/
theorem cor_new_inf_families_mod3_a23 (α n : ℕ) :
    oddColoredPartitionCount 23
        (3 ^ (2 * α + 3) * n + (207 * 3 ^ (2 * α) - 7) / 8) ≡ 0 [MOD 3] := by
  have h := mod3_infinite_family_of_shift (t := 7) (by decide)
    (by rw [sShift_odd (by decide)]) α n
  simpa only [show 3 * 7 + 2 = 23 by decide, shiftOffset,
    show 8 * (18 + 7) + 7 = 207 by decide] using h

/-- Simultaneous statement of the infinite families of modulo-$3$ congruences for $a_{20}$ and
$a_{23}$ for all $\alpha \ge 0$ and all $n \ge 0$. -/
theorem cor_new_inf_families_mod3 (α n : ℕ) :
    oddColoredPartitionCount 20
        (3 ^ (2 * α + 3) * n + (198 * 3 ^ (2 * α) - 6) / 8) ≡ 0 [MOD 3] ∧
      oddColoredPartitionCount 23
        (3 ^ (2 * α + 3) * n + (207 * 3 ^ (2 * α) - 7) / 8) ≡ 0 [MOD 3] :=
  ⟨cor_new_inf_families_mod3_a20 α n, cor_new_inf_families_mod3_a23 α n⟩

/-- Generalization of modulo-$3$ divisibilities along $27$-color shifts: for all $j \ge 0$,
$0 \le t \le 8$, and $n \ge 0$, $a_{27j + 3t + 2}(27 n + (18 + t)) \equiv 0 \pmod{3}$. -/
theorem cor_mod3_fullgeneralization (j t : ℕ) (ht : t ≤ 8) (n : ℕ) :
    oddColoredPartitionCount (27 * j + 3 * t + 2) (27 * n + (18 + t)) ≡ 0 [MOD 3] := by
  rw [show 27 * j + 3 * t + 2 = (3 * t + 2) + j * 3 ^ 3 by ring, show (27 : ℕ) = 3 ^ 3 by decide]
  exact oddColoredPartitionCount_add_mul_prime_pow_modEq_zero (by decide : Nat.Prime 3)
    (by omega : 1 ≤ 3 * t + 2) (by omega : 18 + t < 3 ^ 3)
    (dissect_27_mod3_divisibility_zero t ht) j n

end Papers.arxiv_2510_01572
